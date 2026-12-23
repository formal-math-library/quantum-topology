import Canon.HigherCat.ModelObject
import Canon.HigherCat.DualizableCore.Sanity
import Canon.HigherCat.InvertibleObj.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.InftyNCat.Witnesses.Monoid
import Canon.HigherCat.LoopGamma
import Canon.InfinityCat.Equivalence
import Canon.Lemmas.HigherCat.InftyNCatFiniteProducts
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherCat.InftyNCatPointHom
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Models.NerveConeConverse
import Canon.HigherCat.ModelObject.Witnesses.DiscreteNerve
import Canon.Lemmas.CobordismProgram.Models.SpecialObjects
import Canon.Lemmas.CobordismProgram.Models.ThickenedModel
import Canon.Lemmas.CobordismProgram.Models.TriangleHomotopy
import Canon.Lemmas.SSet.LabelledEdges
import Canon.Lemmas.Quasicategory.NerveConstantProduct
import Canon.Lemmas.Quasicategory.NerveLimit
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Tests of symmetric monoidal objects of a model of (∞,n)-categories

In the nerve of a category the symmetric monoidal objects given by functors are exactly the
special `Γ`-objects, so a `Γ`-set of powers whose Segal morphisms are no projections gives none,
and neither does the constant diagram at the least element of `{0 < 1}`.  In the nerve of the
homotopy category they are the symmetric monoidal complete n-fold Segal spaces.

A map from the nerve of the category of complete n-fold Segal spaces is a model exactly when its
target is an ∞-category and it is a localisation at the levelwise weak equivalences; models exist,
the identity is none, and in each model every symmetric monoidal complete n-fold Segal space is a
symmetric monoidal object.

In a model the path components of the space of objects are those of the core, so isomorphic
objects give one component.  Every natural transformation gives a symmetric monoidal functor, and
between monoids every one acts on objects as exactly one homomorphism.
Evaluations exist, their values on functors are composites, two of them at one object are
homotopic and they follow natural transformations; so they separate the identity of the natural
numbers from the zero homomorphism, and a constant map is none.  For a `Γ`-object with discrete
levels the fully dualizable objects are the images of its fully dualizable objects, whatever
presentation witnesses them: among the natural numbers `0` is fully dualizable and `1` is not.
In a category with duals every object is fully dualizable.
In the category of the line and the zero space the zero space is fully dualizable without being
invertible, and with identity 2-morphisms added it is no longer fully dualizable: a dual is not
enough.
Finally there are models with a symmetric monoidal object that is no image, which nevertheless
receives symmetric monoidal functors with evaluations and has fully dualizable objects.
-/

namespace HigherCat

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite
open HT.Witnesses.AlgebraicTopology.Quasicategory.FormalModuli.Basic
open InfinityCat.ProductLocalization (exists_homotopy_of_triangle exists_isLimitOfDiagram_map
  toCodiscrete toCodiscrete_app_vertex isEquivalence_lift_id_const)

namespace ModelObjectSanity

open InftyNCat SymmMonoidalObject StrictModel SSet.DiscreteNerve

/-! ### Products in nerves -/

/-- A functor from `Γ` to a category whose values are products of copies of the value at `⟨1⟩`
along the Segal morphisms gives a symmetric monoidal object in the nerve of the category. -/
noncomputable def ofFunctor {E : Type u} [SmallCategory E] (F : AsSmall.{u} SegalGamma ⥤ E)
    (h : ∀ m : ℕ, Nonempty (IsLimit (Fan.mk (F.obj (AsSmall.up.obj m))
      fun β : ULift.{u} (Fin m) => F.map (AsSmall.up.map (SegalGamma.segalMorphism m β.down))))) :
    SymmMonoidalObject (nerve E) where
  diagram := nerveMap F
  segal := fun m => by
    obtain ⟨hm⟩ := h m
    obtain ⟨c, hc₁, hc₂, hc₃⟩ := SSet.DiscreteNerve.exists_limitCone_discreteDiagram _ hm
    have hv : ∀ k : SegalGamma, (nerveMap F).app _ (SegalGamma.vertex.{u} k) =
        nerveEquiv.symm (F.obj (AsSmall.up.obj k)) := fun k => ComposableArrows.ext₀ rfl
    rw [hv, hv]
    exact ⟨c, hc₁, hc₂, fun β => (hc₃ (ULift.up β)).trans
      (ComposableArrows.ext₁ rfl rfl (eq_eqToHom _ _ rfl))⟩

/-- A product in the nerve of a category is a product in the category. -/
theorem isLimit_of_limitCone_discreteDiagram {E : Type u} [SmallCategory E] {ι : Type u} {a : E}
    {b : ι → E} (π : ∀ i, a ⟶ b i)
    (c : (SSet.coneSpace (SSet.discreteDiagram fun i => nerveEquiv.symm (b i))) _⦋0⦌)
    (hc : SSet.IsLimitCone c) (ha : SSet.coneApex c = nerveEquiv.symm a)
    (hl : ∀ i, SSet.edgeOfArrowVertex (O := nerve E)
      ((SSet.evalAt _ ((Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app _
          (SSet.stdSimplex.obj₀Equiv.symm 0))).app _ (SSet.coneLegs c)) =
        ComposableArrows.mk₁ (π i)) :
    Nonempty (IsLimit (Fan.mk a π)) := by
  let P : Discrete ι ⥤ E := Discrete.functor b
  let e := sigmaPointIso ι
  let g : ι → ((Δ[0] : SSet.{u}) ⟶ nerve (Discrete ι)) :=
    fun i => SSet.yonedaEquiv.symm (nerveEquiv.symm (⟨i⟩ : Discrete ι))
  have hι : ∀ i, Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i ≫ e.hom = g i := Sigma.ι_desc g
  let x : ι → (nerve E) _⦋0⦌ := fun i => nerveEquiv.symm (b i)
  let G : ι → ((Δ[0] : SSet.{u}) ⟶ nerve E) := fun i => SSet.yonedaEquiv.symm (x i)
  have hx : e.hom ≫ nerveMap P = SSet.discreteDiagram x := by
    refine Sigma.hom_ext _ _ fun i => SSet.yonedaEquiv.injective ?_
    rw [← Category.assoc, hι]
    exact Eq.trans (ComposableArrows.ext₀ rfl)
      (congrArg SSet.yonedaEquiv (Sigma.ι_desc G i).symm)
  change (SSet.coneSpace (SSet.discreteDiagram x)) _⦋0⦌ at c
  generalize SSet.discreteDiagram x = q at c hx
  subst hx
  have h₁ := SSet.ShapeIso.isIso_pre_app e (SimplicialCategory.sHom Δ[1] (nerve E))
  have h₀ := SSet.ShapeIso.isIso_pre_app e (SimplicialCategory.sHom Δ[0] (nerve E))
  have : IsIso (SSet.ShapeIso.coneSpaceMap e.hom (nerveMap P)) := by
    unfold SSet.ShapeIso.coneSpaceMap
    apply pullback.map_isIso
  let φ := SSet.ShapeIso.coneSpaceMap e.hom (nerveMap P)
  let d := (inv φ).app _ c
  have hd : φ.app _ d = c := congrArg (fun ψ => ψ.app (op ⦋0⦌) c) (IsIso.inv_hom_id φ)
  have hdl : SSet.IsLimitCone d :=
    (SSet.isHomTerminal_iff_of_iso (asIso φ) d).1 (by rw [← hd] at hc; exact hc)
  obtain ⟨hL⟩ := NerveConeConverse.isLimit_coneOf_of_isLimitCone d hdl
  have hapex : SSet.coneApex d = nerveEquiv.symm a := by
    refine Eq.trans ?_ ((congrArg SSet.coneApex hd).trans ha)
    exact (congrArg (fun ψ : SSet.coneSpace (nerveMap P) ⟶ nerve E => ψ.app _ d)
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _))).symm
  refine ⟨isLimit_of_arrow_eq hL ?_ fun j => ?_⟩
  · exact ((congrArg nerveEquiv hapex).trans (Equiv.apply_symm_apply _ _)).symm
  · obtain ⟨i⟩ := j
    have hlegs : SSet.coneLegs (φ.app _ d) = ((pre e.hom).app _).app _ (SSet.coneLegs d) :=
      congrArg (fun φ : SSet.coneSpace (nerveMap P) ⟶
        (ihom _).obj (SimplicialCategory.sHom Δ[1] (nerve E)) => φ.app (op ⦋0⦌) d)
        (pullback.lift_fst _ _ _)
    have hk : e.hom.app _ ((Sigma.ι (fun _ : ι => (Δ[0] : SSet.{u})) i).app _
        (SSet.stdSimplex.obj₀Equiv.symm 0)) = nerveEquiv.symm (⟨i⟩ : Discrete ι) :=
      (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ nerve (Discrete ι) =>
        φ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) (hι i)).trans (ComposableArrows.ext₀ rfl)
    have hev : ∀ k, (SSet.evalAt (SimplicialCategory.sHom Δ[1] (nerve E)) k).app (op ⦋0⦌)
        (((pre e.hom).app _).app (op ⦋0⦌) (SSet.coneLegs d)) =
        (SSet.evalAt (SimplicialCategory.sHom Δ[1] (nerve E)) (e.hom.app _ k)).app (op ⦋0⦌)
          (SSet.coneLegs d) := fun k =>
      congrArg (fun φ : (ihom (nerve (Discrete ι))).obj
          (SimplicialCategory.sHom Δ[1] (nerve E)) ⟶ SimplicialCategory.sHom Δ[1] (nerve E) =>
        φ.app (op ⦋0⦌) (SSet.coneLegs d)) (SSet.pre_app_comp_evalAt e.hom _ k)
    have h := hl i
    rw [← hd] at h
    replace h := (congrArg SSet.edgeOfArrowVertex ((congrArg _ hlegs).trans (hev _))).symm.trans h
    rw [hk] at h
    replace h := (edgeOfArrowVertex_evalAt_coneLegs.{u} (E := E)
      (p := nerveMap.{u, u} P) d _).symm.trans h
    exact (congrArg (fun A : ComposableArrows E 1 => Arrow.mk (A.map' 0 1))
      ((edge_eq_mk₁ _).symm.trans h)).symm

/-- A symmetric monoidal object of a nerve whose diagram is the nerve of a functor has the Segal
morphisms as product projections. -/
theorem isLimit_of_diagram_eq_nerveMap {E : Type u} [SmallCategory E]
    (F : AsSmall.{u} SegalGamma ⥤ E)
    (D : SymmMonoidalObject (nerve E)) (hD : D.diagram = nerveMap F) (m : ℕ) :
    Nonempty (IsLimit (Fan.mk (F.obj (AsSmall.up.obj m))
      fun β : ULift.{u} (Fin m) =>
        F.map (AsSmall.up.map (SegalGamma.segalMorphism m β.down)))) := by
  have hv : ∀ k : SegalGamma, (nerveMap F).app _ (SegalGamma.vertex.{u} k) =
      nerveEquiv.symm (F.obj (AsSmall.up.obj k)) := fun k => ComposableArrows.ext₀ rfl
  have h := D.segal m
  rw [hD, hv, hv] at h
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := h
  exact isLimit_of_limitCone_discreteDiagram _ c hc₁ hc₂ fun i => (hc₃ i.down).trans
      (ComposableArrows.ext₁ rfl rfl (eq_eqToHom _ _ rfl))

/-- In the nerve of a category the symmetric monoidal objects are the special `Γ`-objects: a
functor from `Γ` underlies one exactly when the images of the Segal morphisms are the projections
of products. -/
theorem exists_diagram_eq_nerveMap_iff {E : Type u} [SmallCategory E]
    (F : AsSmall.{u} SegalGamma ⥤ E) :
    (∃ D : SymmMonoidalObject (nerve E), D.diagram = nerveMap F) ↔
      ∀ m : ℕ, Nonempty (IsLimit (Fan.mk (F.obj (AsSmall.up.obj m))
        fun β : ULift.{u} (Fin m) =>
          F.map (AsSmall.up.map (SegalGamma.segalMorphism m β.down)))) :=
  ⟨fun ⟨D, hD⟩ => isLimit_of_diagram_eq_nerveMap F D hD, fun h => ⟨ofFunctor F h, rfl⟩⟩

/-! ### A product that is not along the Segal morphisms -/

/-- The sets of subsets of `{1, …, m}`: a pointed map sends a subset on which it is injective
with no value `0` to its image and every other subset to the empty one.  Each value is a power
of the value at `⟨1⟩`. -/
def subsetsGamma : SegalGamma ⥤ Type where
  obj m := Finset (Fin m)
  map {m k} f := ↾fun S : Finset (Fin m) =>
    if (∀ i ∈ S, (f.hom.toFun i.succ).val ≠ 0) ∧
        ∀ i ∈ S, ∀ i' ∈ S, (f.hom.toFun i.succ).val = (f.hom.toFun i'.succ).val → i = i'
    then Finset.univ.filter fun j : Fin k => ∃ i ∈ S, (f.hom.toFun i.succ).val = j.val + 1 else ∅
  map_id m := by
    refine ConcreteCategory.hom_ext _ _ fun S : Finset (Fin m) => ?_
    change (if (∀ i ∈ S, (i.succ).val ≠ 0) ∧
        ∀ i ∈ S, ∀ i' ∈ S, (i.succ).val = (i'.succ).val → i = i'
      then Finset.univ.filter fun j : Fin m => ∃ i ∈ S, (i.succ).val = j.val + 1 else ∅) = S
    rw [if_pos ⟨fun i _ => by simp, fun i _ i' _ h => Fin.succ_injective _ (Fin.ext h)⟩]
    ext j
    simp [Fin.val_inj]
  map_comp {m k l} f g := by
    refine ConcreteCategory.hom_ext _ _ fun S : Finset (Fin m) => ?_
    let m₀ : ℕ := m
    let k₀ : ℕ := k
    let l₀ : ℕ := l
    let F : Fin (m₀ + 1) → Fin (k₀ + 1) := f.hom.toFun
    let G : Fin (k₀ + 1) → Fin (l₀ + 1) := g.hom.toFun
    have hG : (G 0).val = 0 := congrArg Fin.val g.hom.map_point
    let P : ∀ {a b : ℕ}, (Fin (a + 1) → Fin (b + 1)) → Finset (Fin a) → Prop := fun H T =>
      (∀ i ∈ T, (H i.succ).val ≠ 0) ∧
        ∀ i ∈ T, ∀ i' ∈ T, (H i.succ).val = (H i'.succ).val → i = i'
    let im : ∀ {a b : ℕ}, (Fin (a + 1) → Fin (b + 1)) → Finset (Fin a) → Finset (Fin b) :=
      fun H T => Finset.univ.filter fun j => ∃ i ∈ T, (H i.succ).val = j.val + 1
    change (if P (G ∘ F) S then im (G ∘ F) S else ∅) =
      if P G (if P F S then im F S else ∅) then im G (if P F S then im F S else ∅) else ∅
    have him : P F S → ∀ i ∈ S, ∃ j ∈ im F S, j.succ = F i.succ := fun hF i hi => by
      obtain ⟨j, hj⟩ := Fin.eq_succ_of_ne_zero fun h => hF.1 i hi (congrArg Fin.val h)
      refine ⟨j, ?_, hj.symm⟩
      simp only [im, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, by rw [hj, Fin.val_succ]⟩
    have hmem : ∀ j ∈ im F S, ∃ i ∈ S, F i.succ = j.succ := fun j hj => by
      simp only [im, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      obtain ⟨i, hi, hij⟩ := hj
      exact ⟨i, hi, Fin.ext (hij.trans (Fin.val_succ j).symm)⟩
    by_cases hF : P F S
    · rw [if_pos hF]
      by_cases hGF : P (G ∘ F) S
      · have hG' : P G (im F S) := by
          refine ⟨fun j hj => ?_, fun j hj j' hj' h => ?_⟩
          · obtain ⟨i, hi, hij⟩ := hmem j hj
            rw [← hij]; exact hGF.1 i hi
          · obtain ⟨i, hi, hij⟩ := hmem j hj
            obtain ⟨i', hi', hij'⟩ := hmem j' hj'
            obtain rfl := hGF.2 i hi i' hi' (by
              simp only [Function.comp_apply, hij, hij']; exact h)
            exact Fin.succ_injective _ (hij.symm.trans hij')
        rw [if_pos hGF, if_pos hG']
        ext p
        simp only [im, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨i, hi, hip⟩
          obtain ⟨j, hj, hji⟩ := him hF i hi
          refine ⟨j, ?_, by rw [hji]; exact hip⟩
          simpa only [im, Finset.mem_filter, Finset.mem_univ, true_and] using hj
        · rintro ⟨j, ⟨i, hi, hij⟩, hjp⟩
          refine ⟨i, hi, ?_⟩
          rw [Function.comp_apply,
            show F i.succ = j.succ from Fin.ext (hij.trans (Fin.val_succ j).symm)]
          exact hjp
      · rw [if_neg hGF, if_neg]
        intro hG'
        refine hGF ⟨fun i hi => ?_, fun i hi i' hi' h => ?_⟩
        · obtain ⟨j, hj, hji⟩ := him hF i hi
          rw [Function.comp_apply, ← hji]; exact hG'.1 j hj
        · obtain ⟨j, hj, hji⟩ := him hF i hi
          obtain ⟨j', hj', hji'⟩ := him hF i' hi'
          simp only [Function.comp_apply, ← hji, ← hji'] at h
          exact hF.2 i hi i' hi' (congrArg Fin.val (hji.symm.trans
            ((congrArg Fin.succ (hG'.2 j hj j' hj' h)).trans hji')))
    · have hGF : ¬ P (G ∘ F) S := fun h => hF ⟨fun i hi h0 => h.1 i hi (by
        rw [Function.comp_apply, show F i.succ = 0 from Fin.ext h0]; exact hG),
        fun i hi i' hi' h' => h.2 i hi i' hi' (by
          simp only [Function.comp_apply, Fin.ext h'])⟩
      rw [if_neg hF, if_neg hGF]
      split_ifs <;> simp [im]

/-- The subsets form no symmetric monoidal object although each value is a power of the value at
`⟨1⟩`: the pair of Segal morphisms sends both `∅` and `{1, 2}` to two empty subsets. -/
theorem not_exists_diagram_eq_subsets :
    (∀ m : ℕ, Nonempty (subsetsGamma.obj m ≅ (Fin m → subsetsGamma.obj (1 : ℕ)))) ∧
      ¬ ∃ D : SymmMonoidalObject (nerve (AsSmall.{1} Type)),
        D.diagram = nerveMap (AsSmall.down ⋙ subsetsGamma ⋙ AsSmall.up :
          AsSmall.{1} SegalGamma ⥤ AsSmall.{1} Type) := by
  refine ⟨fun m => ⟨(Fintype.equivOfCardEq (α := Finset (Fin m)) (β := Fin m → Finset (Fin 1))
    (by simp)).toIso⟩, fun ⟨D, hD⟩ => ?_⟩
  obtain ⟨hl⟩ := isLimit_of_diagram_eq_nerveMap _ D hD 2
  let Γ₂ : AsSmall.{1} Type := AsSmall.up.obj PUnit
  let pt : Finset (Fin 2) → (Γ₂ ⟶ AsSmall.up.obj (subsetsGamma.obj (2 : ℕ))) := fun S =>
    AsSmall.up.map (↾fun _ => S)
  have h := hl.hom_ext (f := pt Finset.univ) (f' := pt ∅) fun ⟨⟨β⟩⟩ => by
    refine ULift.ext _ _ (ConcreteCategory.hom_ext _ _ fun _ => ?_)
    change subsetsGamma.map (SegalGamma.segalMorphism 2 β) (Finset.univ : Finset (Fin 2)) =
      subsetsGamma.map (SegalGamma.segalMorphism 2 β) (∅ : Finset (Fin 2))
    fin_cases β <;> rfl
  have h' := ConcreteCategory.congr_hom (congrArg ULift.down h) PUnit.unit
  exact Finset.univ_nonempty.ne_empty (h' : (Finset.univ : Finset (Fin 2)) = ∅)

/-! ### The model given by the homotopy category -/

/-- The map from the nerve of the category of complete n-fold Segal spaces to the nerve of its
homotopy category: composition of chains with the localisation functor. -/
noncomputable def toHomotopyCategory (n : ℕ) :
    nerve (InftyNCat.{u} n) ⟶ nerve (levelwiseWeakEquivalences.{u} n).Localization where
  app _ := ↾fun s => s ⋙ (levelwiseWeakEquivalences.{u} n).Q
  naturality _ _ _ := rfl

/-- The images of the legs of a fan under a functor that preserves the product are product
projections exactly when the image of the map into the product is an isomorphism. -/
theorem nonempty_isLimit_fan_map_iff {E E' : Type*} [Category E] [Category E'] (G : E ⥤ E')
    {ι : Type} {κ : Type*} (e : κ ≃ ι) {X : E} {f : ι → E} [HasProduct f]
    [PreservesLimit (Discrete.functor f) G] (p : ∀ i, X ⟶ f i) :
    Nonempty (IsLimit (Fan.mk (G.obj X) fun j => G.map (p (e j)))) ↔
      IsIso (G.map (Pi.lift p)) := by
  have hP : IsLimit (Fan.mk (G.obj (∏ᶜ f)) fun i => G.map (Pi.π f i)) :=
    isLimitFanMkObjOfIsLimit G _ _ (productIsProduct f)
  have hP' : IsLimit (Fan.mk (G.obj (∏ᶜ f)) fun j => G.map (Pi.π f (e j))) :=
    Fan.IsLimit.mk _
      (fun s => Fan.IsLimit.lift hP fun i => s.proj (e.symm i) ≫
          eqToHom (by rw [e.apply_symm_apply]))
      (fun s j => (Fan.IsLimit.fac hP _ (e j)).trans (by
        have key : ∀ j' (h : j' = j), s.proj j' ≫
            eqToHom (congrArg (fun j => G.obj (f (e j))) h) = s.proj j := by
          rintro j' rfl
          simp
        exact key _ (e.symm_apply_apply j)))
      fun s m hm => Fan.IsLimit.hom_ext hP _ _ fun i => by
        refine Eq.trans ?_ (Fan.IsLimit.fac hP _ i).symm
        rw [← hm (e.symm i), Category.assoc]
        have key : ∀ i' (h : i' = i), G.map (Pi.π f i') ≫
            eqToHom (congrArg (fun i => G.obj (f i)) h) = G.map (Pi.π f i) := by
          rintro i' rfl
          simp
        exact congrArg (m ≫ ·) (key _ (e.apply_symm_apply i)).symm
  have hπ : ∀ j, G.map (Pi.lift p) ≫ G.map (Pi.π f (e j)) = G.map (p (e j)) := fun j => by
    rw [← G.map_comp, Pi.lift_π]
  refine ⟨fun ⟨h⟩ => ?_, fun h => ⟨hP'.ofIsoLimit
    (Cone.ext (asIso (G.map (Pi.lift p))).symm fun ⟨j⟩ => ?_)⟩⟩
  · have : G.map (Pi.lift p) = (h.conePointUniqueUpToIso hP').hom := hP'.hom_ext fun ⟨j⟩ =>
      (hπ j).trans (h.conePointUniqueUpToIso_hom_comp hP' ⟨j⟩).symm
    rw [this]
    infer_instance
  · exact ((IsIso.inv_hom_id_assoc _ _).symm.trans (congrArg (inv _ ≫ ·) (hπ j)))

/-- The map into the product given by the Segal morphisms is a levelwise weak homotopy
equivalence exactly when it is one at every multi-index into the product of the levels. -/
theorem levelwiseWeakEquivalences_pi_lift_iff {n m : ℕ} {E E' : InftyNCat.{u} n}
    (p : Fin m → (E ⟶ E')) :
    levelwiseWeakEquivalences n (Pi.lift p) ↔ ∀ k : (Fin n → SimplexCategory)ᵒᵖ,
      IsWeakEquivalence (Pi.lift fun β => (p β).hom.app k) := by
  have e : ∀ k, (level n k).map (Pi.lift p) ≫ piComparison (level n k) (fun _ : Fin m => E') =
      Pi.lift fun β => (p β).hom.app k := fun k => map_lift_piComparison (level n k) _ _ _
  refine ⟨fun h k => ?_, fun h k => ?_⟩
  · rw [← e]
    exact (h k.unop).comp (isWeakEquivalence_of_isIso _)
  · exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _)
      ((e (op k)).symm ▸ h (op k))

/-- In the model given by the homotopy category the symmetric monoidal objects whose diagram
comes from a `Γ`-object of complete n-fold Segal spaces are the symmetric monoidal complete
n-fold Segal spaces: the Segal maps are asked to be levelwise weak homotopy equivalences. -/
theorem exists_diagram_eq_imageDiagram_toHomotopyCategory_iff {n : ℕ}
    (B : SegalGamma ⥤ InftyNCat.{u} n) :
    (∃ D : SymmMonoidalObject (nerve (levelwiseWeakEquivalences.{u} n).Localization),
        D.diagram = imageDiagram (toHomotopyCategory n) B) ↔
      IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _) := by
  change (∃ D : SymmMonoidalObject (nerve (levelwiseWeakEquivalences.{u} n).Localization),
    D.diagram = nerveMap (AsSmall.down ⋙ B ⋙ (levelwiseWeakEquivalences.{u} n).Q :
      AsSmall.{u + 1} SegalGamma ⥤ (levelwiseWeakEquivalences.{u} n).Localization)) ↔ _
  refine (exists_diagram_eq_nerveMap_iff _).trans ⟨fun h => ⟨⟨fun m => (B.obj m).property.1,
    fun m k => ?_⟩, fun m => (B.obj m).property⟩, fun h m => ?_⟩
  · have := (nonempty_isLimit_fan_map_iff (levelwiseWeakEquivalences.{u} n).Q Equiv.ulift
      fun β : Fin m => B.map (SegalGamma.segalMorphism m β)).1 (h m)
    have hw := mem_levelwiseWeakEquivalences_of_isIso_Q_map
      (Pi.lift fun β : Fin m => B.map (SegalGamma.segalMorphism m β))
    exact (levelwiseWeakEquivalences_pi_lift_iff _).1 hw k
  · refine (nonempty_isLimit_fan_map_iff (levelwiseWeakEquivalences.{u} n).Q Equiv.ulift
      fun β : Fin m => B.map (SegalGamma.segalMorphism m β)).2 ?_
    exact Localization.inverts _ (levelwiseWeakEquivalences.{u} n) _
      ((levelwiseWeakEquivalences_pi_lift_iff _).2 (h.1.2 m))

/-! ### The models -/

section IsModel

variable {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C}

/-- A model is an ∞-category with a map to it that is a localisation at the levelwise weak
equivalences. -/
theorem isModel_iff : IsModel L ↔ SSet.Quasicategory C ∧
    SSet.IsLocalizationAt (fun e => levelwiseWeakEquivalences.{u} n
      (e : ComposableArrows (InftyNCat.{u} n) 1).hom) L := by
  refine ⟨?_, fun ⟨hC, hL⟩ => ⟨⟨C, hC, L, hL⟩, 𝟙 C, ?_, Category.comp_id L⟩⟩
  · rintro ⟨CSS, e, he, rfl⟩
    exact ⟨he.2.1, InfinityCat.isLocalizationAt_comp_of_isEquivalence
      CSS.isLocalization he⟩
  · exact ⟨hC, hC, 𝟙 C, by rw [Category.comp_id]; exact InfinityCat.areNaturallyEquivalent_refl _,
      by rw [Category.comp_id]; exact InfinityCat.areNaturallyEquivalent_refl _⟩

/-- Models exist. -/
theorem exists_isModel (n : ℕ) :
    ∃ (C : SSet.{u + 1}) (L : nerve (InftyNCat.{u} n) ⟶ C), IsModel L := by
  obtain ⟨C, L, hC, hL⟩ := InfinityCat.exists_isLocalizationAt
    (X := nerve (InftyNCat.{u} n)) fun e => levelwiseWeakEquivalences.{u} n
      (e : ComposableArrows (InftyNCat.{u} n) 1).hom
  exact ⟨C, L, isModel_iff.2 ⟨hC, hL⟩⟩

/-- An edge of a nerve with the simplex of a morphism names that morphism. -/
theorem arrowMk_homEquiv_of_edge_eq_mk₁ {E : Type*} [Category E] {x y : ComposableArrows E 0}
    (e : (nerve E).Edge x y) {a b : E} (f : a ⟶ b) (h : e.edge = ComposableArrows.mk₁ f) :
    Arrow.mk (nerve.homEquiv e) = Arrow.mk f :=
  ComposableArrows.arrowEquiv.symm.injective (a₁ := Arrow.mk _) (a₂ := Arrow.mk _)
    ((nerve.mk₁_homEquiv_apply e).trans ((ComposableArrows.mk₁_hom _).trans h))

/-- In every model the image of a symmetric monoidal complete n-fold Segal space is a symmetric
monoidal object. -/
theorem exists_symmMonoidalObject (hLm : IsModel L) (B : SegalGamma ⥤ InftyNCat.{u} n)
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _)) :
    ∃ D : SymmMonoidalObject C, D.diagram = imageDiagram L B := by
  obtain ⟨hC, hL⟩ := isModel_iff.1 hLm
  refine ⟨⟨imageDiagram L B, fun m => exists_isLimitOfDiagram_map (gammaNerveMap B) hL
    (SegalGamma.segalEdge m) ?_⟩, rfl⟩
  have h := (levelwiseWeakEquivalences_pi_lift_iff
    fun β : Fin m => B.map (SegalGamma.segalMorphism m β)).2 (hB.1.2 m)
  have hβ : ∀ β : Fin m, nerve.homEquiv ((SegalGamma.segalEdge m β).map (gammaNerveMap B)) =
      B.map (SegalGamma.segalMorphism m β) := fun β =>
    Arrow.mk_injective _ _ (arrowMk_homEquiv_of_edge_eq_mk₁ _ _
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  exact (congrArg (fun q : ∀ _ : Fin m, (B.obj m ⟶ B.obj (1 : ℕ)) =>
    levelwiseWeakEquivalences n (Pi.lift q)) (funext hβ)).mpr h

end IsModel

/-! ### Commutative monoids -/

/-- The image of a `Γ`-object in the strict model is the nerve of a functor. -/
theorem imageDiagram_toStrict (n : ℕ) (B : SegalGamma ⥤ InftyNCat.{u} n) :
    imageDiagram (toStrict n) B =
      nerveMap (AsSmall.down ⋙ B ⋙ AsSmall.up : AsSmall.{u + 1} SegalGamma ⥤ Strict.{u} n) :=
  rfl

/-- A commutative monoid is a symmetric monoidal object of the strict model. -/
noncomputable def monoidModelObject (n : ℕ) (M : Type u) [AddCommMonoid M] :
    SymmMonoidalObject (nerve (Strict.{u} n)) :=
  ofFunctor (AsSmall.down ⋙ monoidObject n M ⋙ AsSmall.up) (nonempty_isLimit_monoidObject n M)

/-- A commutative monoid is a symmetric monoidal object, the image of its `Γ`-object. -/
theorem exists_diagram_eq_imageDiagram (n : ℕ) (M : Type u) [AddCommMonoid M] :
    ∃ D : SymmMonoidalObject (nerve (Strict.{u} n)),
      D.diagram = imageDiagram (toStrict n) (monoidObject n M) :=
  ⟨monoidModelObject n M, rfl⟩

/-! ### Objects -/

/-- The maps from the point to an (∞,n)-category are its objects. -/
theorem pick_bijective {n : ℕ} (A : InftyNCat.{u} n) :
    Function.Bijective (pick : A.obj.Obj → (point n ⟶ A)) := by
  refine ⟨fun x y h => ?_, fun f => ⟨SSet.yonedaEquiv (f.hom.app (op (zeroIndex n))), ?_⟩⟩
  · have h₀ : toZero (zeroIndex n) = 𝟙 (zeroIndex n) := funext fun i => Subsingleton.elim _ _
    have h' := congrArg (fun f : point n ⟶ A => SSet.yonedaEquiv (f.hom.app (op (zeroIndex n)))) h
    simp only [pick, ObjectProperty.homMk_hom] at h'
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, h₀, op_id, A.obj.map_id] at h'
    exact h'
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun k => SSet.yonedaEquiv.injective ?_))
    refine ((Equiv.apply_symm_apply _ _).trans ?_)
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
      ((f.hom.naturality (toZero k.unop).op).symm.trans (Category.id_comp _)))
    exact (SSet.yonedaEquiv_comp _ _).symm

section General

variable {n : ℕ} {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C) (D : SymmMonoidalObject C)

/-- The objects of `D` are the arrows from the image of the point to `D⟨1⟩`. -/
theorem existsUnique_edge_eq (e : SSet.Edge (imagePoint L) D.underlying) :
    ∃! g : Δ[0] ⟶ objectSpace L D, SSet.mapSpace.edge g = e :=
  SSet.mapSpace.edge_bijective.existsUnique e

/-- A simplex is in the space of fully dualizable objects exactly when its vertices are. -/
theorem mem_fullyDualizableSpace_iff (hLm : IsModel L) {Δ : SimplexCategoryᵒᵖ}
    (s : (objectSpace L D).obj Δ) :
    s ∈ (fullyDualizableSpace L hLm D).obj Δ ↔ ∀ v : ⦋0⦌ ⟶ Δ.unop,
      (objectSpace L D).map v.op s ∈ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) :=
  ⟨fun h v => (fullyDualizableSpace L hLm D).map v.op h,
    fun h v => (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (h v)⟩

/-- The image of a fully dualizable object is fully dualizable. -/
theorem mem_fullyDualizableSpace_of_image (hLm : IsModel L) (D' : SegalGamma ⥤ InftyNCat.{u} n)
    (hD : D.diagram = imageDiagram L D')
    (hD' : IsSymmetricMonoidalComplete (D' ⋙ ObjectProperty.ι _))
    (x : (D'.obj (1 : ℕ)).obj.Obj) (hx : IsFullyDualizable (D' ⋙ ObjectProperty.ι _) x)
    (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge =
      ((nerve.edgeMk (pick x)).map L).edge) :
    v ∈ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) := by
  have hdiag : ∀ k, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ fst _ _ ≫ D.diagram) =
      C.σ 0 (D.diagram.app _ k) := fun k => InfinityCat.component_fst_comp D.diagram k
  refine (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
    ⟨D', fst _ _ ≫ D.diagram, x, C.σ 1 ((nerve.edgeMk (pick x)).map L).edge, hD', ?_, ?_, hx,
      ?_, ?_, ?_⟩
  · rw [← hD]; rfl
  · rfl
  · exact SSet.δ_comp_σ_succ_apply (i := 1) _
  · rw [hdiag]
    refine (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl _).trans ?_
    refine congrArg (C.σ 0) ?_
    rw [((nerve.edgeMk (pick x)).map L).tgt_eq, hD]
    exact congrArg (L.app _) (ComposableArrows.ext₀ rfl)
  · exact (SSet.δ_comp_σ_self_apply (i := 1) _).trans hv.symm

end General


/-- A functor of (∞,n)-categories sends the map that picks an object to the one that picks its
image. -/
theorem pick_comp {n : ℕ} {A B : InftyNCat.{u} n} (x : A.obj.Obj) (g : A ⟶ B) :
    pick x ≫ g = pick ((g.hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun k => SSet.yonedaEquiv.injective ?_))
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
  exact congrArg (fun f : A.obj.obj (op (zeroIndex n)) ⟶ B.obj.obj k => f.app (op ⦋0⦌) x)
    (g.hom.naturality (toZero k.unop).op)

/-- Natural transformations preserve fully dualizable objects. -/
theorem isFullyDualizable_map {n : ℕ} {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (θ : A ⟶ A') {x : (A.obj (1 : ℕ)).Obj} (h : IsFullyDualizable A x) :
    IsFullyDualizable A' (((θ.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌) x) := by
  obtain ⟨E, F, d, hE, hd, he⟩ := h
  exact ⟨E, F ≫ θ, d, hE, hd, IsEquivalentObj.map (θ.app (1 : ℕ)) he⟩

/-! ### Evaluation -/

section Evaluation

variable {n : ℕ} {C : SSet.{u + 1}} (L : nerve (InftyNCat.{u} n) ⟶ C) (hLm : IsModel L)
  (B : SegalGamma ⥤ InftyNCat.{u} n) (D : SymmMonoidalObject C) (b : (B.obj (1 : ℕ)).obj.Obj)

/-- Restricting a product with the space `A` to a vertex of a face. -/
theorem lift_const_comp_δ_whiskerRight (A : SSet.{u}) (i : Fin 3) (j : Fin 2) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 A) ≫
        (SSet.stdSimplex.δ i ▷ A) =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (i.succAbove j))) (𝟙 A) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp]
    congr 1
  · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]

/-- In a model an evaluation at every object exists. -/
theorem exists_isEvaluation : ∃ φ, IsEvaluation L hLm B D b φ := by
  have := (isModel_iff.1 hLm).1
  let A := funSpace L hLm B D
  let e := (nerve.edgeMk (pick b)).map L
  let f₁₂ : Δ[1] ⊗ A ⟶ C :=
    SSet.mapSpace.arrows (𝟙 A) ≫ SSet.evalAt C (SegalGamma.vertex (1 : ℕ))
  have hval : ∀ p : SegalGamma.liftedNerve.{u + 1} ⟶ C,
      (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app (op ⦋0⦌) (SSet.diagramVertex p) =
        p.app _ (SegalGamma.vertex (1 : ℕ)) := fun p =>
    (SSet.NerveLimit.evalAt_app _ _).trans (SSet.InitialVertex.ev_diagramVertex _ _)
  have h₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ f₁₂ =
      SSet.const ((imageDiagram L B).app _ (SegalGamma.vertex (1 : ℕ))) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [SSet.mapSpace.lift_const_zero_comp_arrows, SSet.const_comp, hval]
  have h₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ f₁₂ =
      SSet.const D.underlying := by
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [SSet.mapSpace.lift_const_one_comp_arrows, SSet.const_comp, hval]
  have hb₀ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫
      fst _ _ ≫ SSet.yonedaEquiv.symm e.edge = SSet.const (imagePoint L) := by
    rw [lift_fst_assoc, SSet.const_comp, SSet.Edge.yonedaEquiv_symm_app_zero]
  have hb₁ : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫
      fst _ _ ≫ SSet.yonedaEquiv.symm e.edge =
        SSet.const ((imageDiagram L B).app _ (SegalGamma.vertex (1 : ℕ))) := by
    rw [lift_fst_assoc, SSet.const_comp, SSet.Edge.yonedaEquiv_symm_app_one]
    exact congrArg SSet.const (congrArg (L.app _) (ComposableArrows.ext₀ rfl))
  have hδ : ∀ j : Fin 2, (SSet.stdSimplex.δ j ▷ A : Δ[0] ⊗ A ⟶ Δ[1] ⊗ A) =
      snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (j.succAbove 0))) (𝟙 A) := by
    intro j
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const]
      fin_cases j
      · exact (congrArg _ SSet.stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)
      · exact (congrArg _ SSet.stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  have sq : (SSet.stdSimplex.δ (0 : Fin 2) ▷ A) ≫ fst _ _ ≫ SSet.yonedaEquiv.symm e.edge =
      (SSet.stdSimplex.δ (1 : Fin 2) ▷ A) ≫ f₁₂ := by
    rw [hδ 0, hδ 1, Category.assoc, Category.assoc]
    exact congrArg (snd _ _ ≫ ·) (hb₁.trans h₀.symm)
  have hpo := SSet.horn₂₁.isPushout.map (tensorRight A)
  let g : (Λ[2, 1] : SSet.{u + 1}) ⊗ A ⟶ C :=
    hpo.desc (fst _ _ ≫ SSet.yonedaEquiv.symm e.edge) f₁₂ sq
  have hC : SSet.innerFibrations (terminal.from C) :=
    ((SSet.quasicategory_iff_innerFibration C).1 inferInstance).mem
  have := (SSet.innerAnodyneExtensions.horn_ι (n := 2) (i := 1) (by decide)
    (by decide)).whiskerRight
    A _ hC
  have sq' : CommSq g (Λ[2, 1].ι ▷ A) (terminal.from C) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let s : Δ[2] ⊗ A ⟶ C := sq'.lift
  have hs₂ : (SSet.stdSimplex.δ 2 ▷ A) ≫ s = fst _ _ ≫ SSet.yonedaEquiv.symm e.edge := by
    refine Eq.trans ?_ (hpo.inl_desc _ _ sq)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) sq'.fac_left)
    rw [← Category.assoc]
    exact congrArg (· ≫ s) ((congrArg (· ▷ A) (SSet.horn.ι_ι 1 2 (by simp)).symm).trans
      (comp_whiskerRight _ _ _))
  have hs₀ : (SSet.stdSimplex.δ 0 ▷ A) ≫ s = f₁₂ := by
    refine Eq.trans ?_ (hpo.inr_desc _ _ sq)
    refine Eq.trans ?_ (congrArg (_ ≫ ·) sq'.fac_left)
    rw [← Category.assoc]
    exact congrArg (· ≫ s) ((congrArg (· ▷ A) (SSet.horn.ι_ι 1 0 (by simp)).symm).trans
      (comp_whiskerRight _ _ _))
  have hv : ∀ (i i' : Fin 3) (j j' : Fin 2), i.succAbove j = i'.succAbove j' →
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) (𝟙 A) ≫ (SSet.stdSimplex.δ i ▷ A) ≫ s =
        lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j')) (𝟙 A) ≫
          (SSet.stdSimplex.δ i' ▷ A) ≫ s := fun i i' j j' h => by
    rw [← Category.assoc, ← Category.assoc, lift_const_comp_δ_whiskerRight,
      lift_const_comp_δ_whiskerRight, h]
  refine ⟨SSet.mapSpace.ofArrows ((SSet.stdSimplex.δ 1 ▷ A) ≫ s) ?_ ?_, s, hs₂, hs₀,
    (SSet.mapSpace.arrows_ofArrows _ _ _).symm⟩
  · rw [hv 1 2 0 0 (by decide), hs₂, hb₀]
  · rw [hv 1 0 1 1 (by decide), hs₀, h₁]

/-- The value of an evaluation at a functor `g` is a composite of the arrow that picks `b` and
the component of `g` at `⟨1⟩`. -/
theorem exists_simplex_of_isEvaluation {φ : funSpace L hLm B D ⟶ objectSpace L D}
    (hφ : IsEvaluation L hLm B D b φ) (g : Δ[0] ⟶ funSpace L hLm B D) :
    ∃ σ : C _⦋2⦌, C.δ 2 σ = ((nerve.edgeMk (pick b)).map L).edge ∧
      C.δ 0 σ = (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app _ (SSet.mapSpace.edge g).edge ∧
      C.δ 1 σ = (SSet.mapSpace.edge (g ≫ φ)).edge := by
  obtain ⟨s, h₂, h₀, h₁⟩ := hφ
  let A := funSpace L hLm B D
  refine ⟨SSet.yonedaEquiv (lift (𝟙 Δ[2]) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ g) ≫ s), ?_⟩
  have hface : ∀ i : Fin 3, C.δ i (SSet.yonedaEquiv
      (lift (𝟙 Δ[2]) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ g) ≫ s)) =
      SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ g) ≫
        (SSet.stdSimplex.δ i ▷ A) ≫ s) := fun i => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
    refine congrArg SSet.yonedaEquiv (congrArg (· ≫ s) ?_)
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, Category.id_comp]
    · rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, lift_snd, ← Category.assoc]
      exact congrArg (· ≫ g) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have harr : ∀ {X : SSet.{u + 1}} {x y : X _⦋0⦌} (f : A ⟶ X.mapSpace x y),
      lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ g) ≫ SSet.mapSpace.arrows f =
        lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          SSet.mapSpace.arrows (g ≫ f) := fun f => by
    rw [SSet.mapSpace.arrows_comp, ← Category.assoc, lift_whiskerLeft]
  refine ⟨?_, ?_, ?_⟩
  · rw [hface, h₂, lift_fst_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · rw [hface, h₀]
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ SSet.evalAt C _) ((harr (𝟙 A)).trans
        (congrArg (fun f => lift _ _ ≫ SSet.mapSpace.arrows f) (Category.comp_id g)))))).trans ?_
    exact SSet.yonedaEquiv_comp _ _
  · rw [hface, h₁]
    exact congrArg SSet.yonedaEquiv (harr φ)

end Evaluation

/-! ### Uniqueness of evaluation -/

/-- In an ∞-category two coherent families of composites of the same two families of arrows are
homotopic. -/
theorem exists_homotopy_of_simplices {X : SSet.{v}} [SSet.Quasicategory X] {x y : X _⦋0⦌}
    {A : SSet.{v}} (φ φ' : A ⟶ X.mapSpace x y) (f g : Δ[1] ⊗ A ⟶ X)
    (hg : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 A) ≫ g = SSet.const y)
    (s s' : Δ[2] ⊗ A ⟶ X) (hs₂ : (SSet.stdSimplex.δ 2 ▷ A) ≫ s = f)
    (hs₀ : (SSet.stdSimplex.δ 0 ▷ A) ≫ s = g)
    (hs₁ : (SSet.stdSimplex.δ 1 ▷ A) ≫ s = SSet.mapSpace.arrows φ)
    (hs₂' : (SSet.stdSimplex.δ 2 ▷ A) ≫ s' = f)
    (hs₀' : (SSet.stdSimplex.δ 0 ▷ A) ≫ s' = g)
    (hs₁' : (SSet.stdSimplex.δ 1 ▷ A) ≫ s' = SSet.mapSpace.arrows φ') :
    ∃ h : A ⊗ Δ[1] ⟶ X.mapSpace x y, SSet.ι₀ ≫ h = φ ∧ SSet.ι₁ ≫ h = φ' := by
  let c : ∀ {m : ℕ}, ((Δ[m] : SSet.{v}) ⊗ A ⟶ X) → (Δ[m] ⟶ (ihom A).obj X) :=
    fun t => curry ((β_ _ _).hom ≫ t)
  have hc : ∀ {m k : ℕ} (d : (Δ[m] : SSet.{v}) ⟶ Δ[k]) (t : Δ[k] ⊗ A ⟶ X),
      d ≫ c t = c ((d ▷ A) ≫ t) := fun d t => by
    rw [← curry_natural_left, ← Category.assoc, BraidedCategory.braiding_naturality_right,
      Category.assoc]
  let f₀ : (Δ[2] : SSet.{v}) ⟶ (ihom A).obj X := SSet.stdSimplex.σ 1 ≫ c g
  have hσ₂ : (SSet.stdSimplex.δ 2 : (Δ[1] : SSet.{v}) ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 1 = 𝟙 _ := by
    refine SSet.yonedaEquiv.injective ?_
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t <;> rfl
  have hσ₁ : (SSet.stdSimplex.δ 1 : (Δ[1] : SSet.{v}) ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 1 = 𝟙 _ := by
    refine SSet.yonedaEquiv.injective ?_
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t <;> rfl
  have hσ₀ : (SSet.stdSimplex.δ 0 : (Δ[1] : SSet.{v}) ⟶ Δ[2]) ≫ SSet.stdSimplex.σ 1 =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
    refine SSet.yonedaEquiv.injective ?_
    apply SSet.stdSimplex.ext
    intro t
    fin_cases t <;> rfl
  obtain ⟨φ₃, hφ₀, hφ₂, hφ₃⟩ := SSet.horn₃₁.exists_desc f₀ (c s') (c s)
    (by rw [← Category.assoc, hσ₂, Category.id_comp, hc, hs₀])
    (by rw [← Category.assoc, hσ₁, Category.id_comp, hc, hs₀'])
    (by rw [hc, hc, hs₂, hs₂'])
  obtain ⟨τ, hτ⟩ := SSet.Quasicategory.hornFilling (by decide) (by decide) φ₃
  have hd : ∀ (k : Fin 4) (hk : k ≠ 1), SSet.stdSimplex.δ k ≫ τ = SSet.horn.ι 1 k hk ≫ φ₃ :=
    fun k hk => by rw [hτ, ← Category.assoc, SSet.horn.ι_ι]
  let T : (Δ[2] : SSet.{v}) ⊗ A ⟶ X :=
    (β_ _ _).inv ≫ uncurry (SSet.stdSimplex.δ 1 ≫ τ)
  have hT : ∀ (d : (Δ[1] : SSet.{v}) ⟶ Δ[2]) (t : Δ[1] ⊗ A ⟶ X),
      d ≫ SSet.stdSimplex.δ 1 ≫ τ = c t → (d ▷ A) ≫ T = t := by
    intro d t h
    have h' := congrArg uncurry h
    rw [uncurry_natural_left, uncurry_curry] at h'
    rw [← cancel_epi (β_ A Δ[1]).hom, ← Category.assoc, ← BraidedCategory.braiding_naturality_right]
    simpa [T] using h'
  have e : ∀ (i : Fin 3) (j : Fin 4) (i' : Fin 3),
      (∀ t : Fin 2, (1 : Fin 4).succAbove (i.succAbove t) = j.succAbove (i'.succAbove t)) →
      (SSet.stdSimplex.δ i : (Δ[1] : SSet.{v}) ⟶ Δ[2]) ≫ SSet.stdSimplex.δ (1 : Fin 4) =
        SSet.stdSimplex.δ i' ≫ SSet.stdSimplex.δ j := fun i j i' h => by
    refine SSet.yonedaEquiv.injective ?_
    apply SSet.stdSimplex.ext
    exact h
  have h2 : (SSet.stdSimplex.δ 2 ▷ A) ≫ T = SSet.mapSpace.arrows φ := hT _ _ (by
    rw [← Category.assoc, e 2 3 1 (by decide), Category.assoc, hd 3 (by decide), hφ₃, hc, hs₁])
  have h1 : (SSet.stdSimplex.δ 1 ▷ A) ≫ T = SSet.mapSpace.arrows φ' := hT _ _ (by
    rw [← Category.assoc, e 1 2 1 (by decide), Category.assoc, hd 2 (by decide), hφ₂, hc, hs₁'])
  have h0 : (SSet.stdSimplex.δ 0 ▷ A) ≫ T = snd _ _ ≫ SSet.const y := hT _ _ (by
    rw [← Category.assoc, e 0 0 0 (by decide), Category.assoc, hd 0 (by decide), hφ₀,
      ← Category.assoc, hσ₀, hc, ← hg, ← Category.assoc]
    refine congrArg c (congrArg (· ≫ g) ?_)
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, Category.assoc, lift_fst, SSet.comp_const, SSet.comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id])
  exact exists_homotopy_of_triangle φ φ' T h2 h1 h0

/-- In a model two evaluations at the same object are homotopic, so evaluation is
determined up to homotopy. -/
theorem exists_homotopy_of_isEvaluation {n : ℕ} {C : SSet.{u + 1}}
    (L : nerve (InftyNCat.{u} n) ⟶ C) (hLm : IsModel L) (B : SegalGamma ⥤ InftyNCat.{u} n)
    (D : SymmMonoidalObject C)
    (b : (B.obj (1 : ℕ)).obj.Obj) {φ φ' : funSpace L hLm B D ⟶ objectSpace L D}
    (hφ : IsEvaluation L hLm B D b φ) (hφ' : IsEvaluation L hLm B D b φ') :
    ∃ h : funSpace L hLm B D ⊗ Δ[1] ⟶ objectSpace L D, SSet.ι₀ ≫ h = φ ∧ SSet.ι₁ ≫ h = φ' := by
  have := (isModel_iff.1 hLm).1
  obtain ⟨s, h₂, h₀, h₁⟩ := hφ
  obtain ⟨s', h₂', h₀', h₁'⟩ := hφ'
  refine exists_homotopy_of_simplices φ φ' _ _ ?_ s s' h₂ h₀ h₁ h₂' h₀' h₁'
  have hval : (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app (op ⦋0⦌)
      (SSet.diagramVertex D.diagram) = D.underlying :=
    (SSet.NerveLimit.evalAt_app _ _).trans (SSet.InitialVertex.ev_diagramVertex _ _)
  have he : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (funSpace L hLm B D)) ≫
      SSet.mapSpace.arrows (𝟙 (funSpace L hLm B D)) ≫ SSet.evalAt C (SegalGamma.vertex (1 : ℕ)) =
        SSet.const D.underlying := by
    refine (Category.assoc _ _ _).symm.trans ?_
    erw [SSet.mapSpace.lift_const_one_comp_arrows, SSet.const_comp, hval]
  exact he

/-! ### Symmetric monoidal functors -/

/-- A homotopy is a vertex of the mapping space of its ends in the ∞-category of diagrams,
with the same components. -/
theorem exists_vertex_of_homotopy {K X : SSet.{v}} (H : K ⊗ Δ[1] ⟶ X) (p q : K ⟶ X)
    (h₀ : SSet.ι₀ ≫ H = p) (h₁ : SSet.ι₁ ≫ H = q) :
    ∃ g : Δ[0] ⟶ SSet.mapSpace (SSet.Fun K X) (SSet.diagramVertex p) (SSet.diagramVertex q),
      ∀ k : K _⦋0⦌, (SSet.evalAt X k).app _ (SSet.mapSpace.edge g).edge =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) := by
  have hδ : ∀ j : Fin 2, (SSet.Fun K X).δ j (SSet.yonedaEquiv (curry H)) =
      SSet.yonedaEquiv (curry ((K ◁ SSet.stdSimplex.δ j) ≫ H)) := fun j => by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left]
  have e₀ : (K ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ H = fst K Δ[0] ≫ p := by
    rw [← h₀, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, SSet.ι₀_snd, SSet.comp_const]
      exact (congrArg _ SSet.stdSimplex.δ_one_eq_const).trans (SSet.comp_const _ _)
  have e₁ : (K ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ H = fst K Δ[0] ≫ q := by
    rw [← h₁, ← Category.assoc]
    refine congrArg (· ≫ H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, SSet.ι₁_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, SSet.ι₁_snd, SSet.comp_const]
      exact (congrArg _ SSet.stdSimplex.δ_zero_eq_const).trans (SSet.comp_const _ _)
  obtain ⟨g, hg⟩ := SSet.mapSpace.edge_bijective.2
    (SSet.Edge.mk (X := SSet.Fun K X) (x₀ := SSet.diagramVertex p) (x₁ := SSet.diagramVertex q)
      (SSet.yonedaEquiv (curry H)) ((hδ 1).trans (by rw [e₀]; rfl))
      ((hδ 0).trans (by rw [e₁]; rfl)))
  refine ⟨g, fun k => ?_⟩
  rw [hg]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [SSet.evalAt, ← Category.assoc]
  conv_rhs => rw [← uncurry_curry H, uncurry_eq, ← Category.assoc]
  refine congrArg (· ≫ (ihom.ev K).app X) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, whiskerLeft_fst, lift_fst]
  · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
      lift_snd_assoc, Category.id_comp]



/-- A vertex of the mapping space of two diagrams is a homotopy between them. -/
theorem exists_homotopy_of_vertex {K X : SSet.{v}} {p q : K ⟶ X}
    (g : Δ[0] ⟶ SSet.mapSpace (SSet.Fun K X) (SSet.diagramVertex p) (SSet.diagramVertex q)) :
    ∃ H : K ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ H = p ∧ SSet.ι₁ ≫ H = q ∧ ∀ k : K _⦋0⦌,
      (SSet.evalAt X k).app _ (SSet.mapSpace.edge g).edge =
        SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) := by
  let e : (Δ[1] : SSet.{v}) ⟶ SSet.Fun K X := SSet.yonedaEquiv.symm (SSet.mapSpace.edge g).edge
  have he : ∀ (j : Fin 2) (r : K ⟶ X),
      (SSet.Fun K X).δ j (SSet.mapSpace.edge g).edge = SSet.diagramVertex r →
      (K ◁ SSet.stdSimplex.δ j) ≫ uncurry e = fst K Δ[0] ≫ r := by
    intro j r hr
    rw [← uncurry_natural_left]
    refine (congrArg uncurry (SSet.yonedaEquiv.injective ?_)).trans (uncurry_curry (fst K Δ[0] ≫ r))
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans hr
  refine ⟨uncurry e, ?_, ?_, fun k => ?_⟩
  · have h := congrArg (fun f => lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ f)
      (he 1 p (SSet.mapSpace.edge g).src_eq)
    simp only [lift_fst_assoc, Category.id_comp] at h
    rw [← h, ← Category.assoc]
    refine congrArg (· ≫ uncurry e) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [SSet.ι₀_fst, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [SSet.ι₀_snd, Category.assoc, whiskerLeft_snd, SSet.stdSimplex.δ_one_eq_const,
        SSet.comp_const, SSet.comp_const]
  · have h := congrArg (fun f => lift (𝟙 K) (SSet.stdSimplex.isTerminalObj₀.from K) ≫ f)
      (he 0 q (SSet.mapSpace.edge g).tgt_eq)
    simp only [lift_fst_assoc, Category.id_comp] at h
    rw [← h, ← Category.assoc]
    refine congrArg (· ≫ uncurry e) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [SSet.ι₁_fst, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [SSet.ι₁_snd, Category.assoc, whiskerLeft_snd, SSet.stdSimplex.δ_zero_eq_const,
        SSet.comp_const, SSet.comp_const]
  · refine ((congrArg ((SSet.evalAt X k).app _) (Equiv.apply_symm_apply SSet.yonedaEquiv
      (SSet.mapSpace.edge g).edge).symm).trans (SSet.yonedaEquiv_comp _ _).symm).trans
      (congrArg SSet.yonedaEquiv ?_)
    rw [SSet.evalAt, ← Category.assoc, uncurry_eq, ← Category.assoc]
    refine congrArg (· ≫ (ihom.ev K).app X) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
        lift_snd_assoc, Category.id_comp]

/-! ### Examples: commutative monoids -/

section Monoid

variable (n : ℕ) {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]

/-- A homomorphism of monoids, as a map of their `Γ`-objects. -/
def monoidHom (f : M →+ N) : monoidObject n M ⟶ monoidObject n N where
  app m := ObjectProperty.homMk ((Functor.const _).map ((SimplicialObject.const (Type u)).map
    (TypeCat.ofHom fun x : Fin m → M => f ∘ x)))
  naturality m k h := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext K
    apply NatTrans.ext
    funext Δ
    ext x
    funext j
    change f (∑ i : Fin m, if h.hom.toFun i.succ = j.succ then (show Fin m → M from x) i else 0) =
      ∑ i : Fin m, if h.hom.toFun i.succ = j.succ then f ((show Fin m → M from x) i) else 0
    rw [map_sum]
    simp only [apply_ite f, map_zero]

/-- A natural transformation between the `Γ`-objects of two monoids is given at `⟨1⟩` by exactly
one homomorphism. -/
theorem existsUnique_monoidHom_of_natTrans
    (θ : monoidObject n M ⟶ monoidObject n N) :
    ∃! f : M →+ N, θ.app (1 : ℕ) = (monoidHom n f).app (1 : ℕ) := by
  let c : ∀ {m : SegalGamma}, (Fin m → M) → (Fin m → N) := fun {m} =>
    ((θ.app m).hom.app (op (zeroIndex n))).app (op ⦋0⦌)
  have hnat : ∀ {m k : SegalGamma} (h : m ⟶ k) (x : Fin m → M),
      c ((gammaOfMonoid M).map h x) = (gammaOfMonoid N).map h (c x) := fun {m k} h x => by
    have e := congrArg (fun φ : (monoidObject n M).obj m ⟶ (monoidObject n N).obj k =>
      (φ.hom.app (op (zeroIndex n))).app (op ⦋0⦌) x) (θ.naturality h)
    exact e
  have hβ : ∀ (x : Fin 2 → M) (β : Fin 2), c (fun _ : Fin 1 => x β) 0 = c x β := fun x β => by
    refine Eq.trans (congrArg (fun z => c z 0) ?_)
      ((congrFun (hnat (SegalGamma.segalMorphism 2 β) x) 0).trans
        (gammaOfMonoid_map_segalMorphism N 2 β (c x) 0))
    funext j
    exact (gammaOfMonoid_map_segalMorphism M 2 β x j).symm
  let fold : SegalGamma.ofNat 2 ⟶ SegalGamma.ofNat 1 :=
    (SegalGamma.homEquiv 2 1).symm ⟨![0, 1, 1], rfl⟩
  have hfold : ∀ i : Fin 2, (SegalGamma.homEquiv 2 1 fold).1 i.succ = 1 := fun i => by
    rw [Equiv.apply_symm_apply]; fin_cases i <;> rfl
  let f : M →+ N :=
    { toFun := fun a => c (fun _ : Fin 1 => a) 0
      map_zero' := by
        let h : SegalGamma.ofNat 0 ⟶ SegalGamma.ofNat 1 :=
          (SegalGamma.homEquiv 0 1).symm ⟨fun _ => 0, rfl⟩
        have hz : ∀ (P : Type u) [AddCommMonoid P] (x : Fin (SegalGamma.ofNat 0) → P) (j : Fin 1),
            (gammaOfMonoid P).map h x j = 0 := fun P _ x j => by
          dsimp [gammaOfMonoid]
          rfl
        have e := congrFun (hnat h (fun i : Fin 0 => i.elim0)) (0 : Fin 1)
        refine Eq.trans (congrArg (fun z => c z 0) ?_) (e.trans ?_)
        · funext j; exact (hz M _ j).symm
        · exact hz N _ (0 : Fin 1)
      map_add' := fun a a' => by
        refine Eq.trans (congrArg (fun z => c z 0) ?_)
          (((congrFun (hnat fold ![a, a']) (0 : Fin 1)).trans
            (gammaOfMonoid_map_fold N fold hfold (c ![a, a']) 0)).trans ?_)
        · funext j; exact (gammaOfMonoid_map_fold M fold hfold ![a, a'] j).symm
        · rw [← hβ, ← hβ]; rfl }
  have hcell : ∀ (K : (Fin n → SimplexCategory)ᵒᵖ) (Δ : SimplexCategoryᵒᵖ) (x : Fin 1 → M),
      ((θ.app (1 : ℕ)).hom.app K).app Δ x = fun j => f (x j) := by
    intro K Δ x
    have e₁ := congrArg (fun φ : ((monoidObject n M).obj (1 : ℕ)).obj.obj (op (zeroIndex n)) ⟶
        ((monoidObject n N).obj (1 : ℕ)).obj.obj K => φ.app Δ x)
      ((θ.app (1 : ℕ)).hom.naturality (toZero K.unop).op)
    refine e₁.trans ?_
    have e₂ := NatTrans.naturality_apply ((θ.app (1 : ℕ)).hom.app (op (zeroIndex n)))
      (SimplexCategory.const Δ.unop ⦋0⦌ 0).op x
    refine e₂.trans (funext fun j => ?_)
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact congrArg (fun z => c z 0) (funext fun i => congrArg x (Subsingleton.elim _ _))
  refine ⟨f, ?_, fun f' hf' => AddMonoidHom.ext fun a => ?_⟩
  · apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext K
    apply NatTrans.ext
    funext Δ
    exact ConcreteCategory.hom_ext _ _ fun x => hcell K Δ x
  · exact (congrArg (fun φ : (monoidObject n M).obj (1 : ℕ) ⟶ (monoidObject n N).obj (1 : ℕ) =>
      (φ.hom.app (op (zeroIndex n))).app (op ⦋0⦌) (fun _ : Fin 1 => a) 0) hf').symm

/-- Each element of a monoid is an object of the monoid in the strict model: exactly one vertex of
the space of objects has as its arrow the one that picks the element. -/
theorem existsUnique_vertex (x : Fin 1 → M) :
    ∃! g : Δ[0] ⟶ objectSpace (toStrict n) (monoidModelObject n M),
      (SSet.mapSpace.edge g).edge =
        ((nerve.edgeMk (pick (A := (monoidObject n M).obj (1 : ℕ)) x)).map (toStrict n)).edge := by
  let e := (nerve.edgeMk (pick (A := (monoidObject n M).obj (1 : ℕ)) x)).map (toStrict n)
  obtain ⟨g, hg, hu⟩ := existsUnique_edge_eq (toStrict n) (monoidModelObject n M)
    (SSet.Edge.mk e.edge e.src_eq (e.tgt_eq.trans (ComposableArrows.ext₀ rfl)))
  exact ⟨g, congrArg SSet.Edge.edge hg, fun g' hg' => hu g' (SSet.Edge.ext hg')⟩

/-- The objects of a monoid in the strict model are its elements: different elements give
different vertices. -/
theorem eq_of_edge_eq {x y : Fin 1 → M}
    (h : ((nerve.edgeMk (pick (A := (monoidObject n M).obj (1 : ℕ)) x)).map (toStrict n)).edge =
      ((nerve.edgeMk (pick (A := (monoidObject n M).obj (1 : ℕ)) y)).map (toStrict n)).edge) :
    x = y := by
  have key : ∀ z : Fin 1 → M,
      ((nerve.edgeMk (pick (A := (monoidObject n M).obj (1 : ℕ)) z)).map (toStrict n)).edge =
        ComposableArrows.mk₁
          ((toStrictFunctor n).map (pick (A := (monoidObject n M).obj (1 : ℕ)) z)) :=
    fun z => ComposableArrows.ext₁ rfl rfl (eq_eqToHom _ _ rfl)
  exact (pick_bijective _).1 (congrArg (fun G => (unStrict n).map G)
    (NerveConeConverse.mk₁_injective ((key x).symm.trans (h.trans (key y)))))

/-- The monoid of the natural numbers has two different objects in the strict model. -/
theorem exists_vertices_objectSpace_ne :
    ∃ g g' : Δ[0] ⟶ objectSpace (toStrict n) (monoidModelObject n ℕ), g ≠ g' := by
  obtain ⟨g, hg, -⟩ := existsUnique_vertex n (fun _ => (0 : ℕ))
  obtain ⟨g', hg', -⟩ := existsUnique_vertex n (fun _ => (1 : ℕ))
  refine ⟨g, g', fun h => zero_ne_one
    (congrFun (eq_of_edge_eq n (x := fun _ => (0 : ℕ)) (y := fun _ => 1) ?_) 0)⟩
  exact hg.symm.trans ((congrArg (fun k => (SSet.mapSpace.edge k).edge) h).trans hg')

/-- The underlying object of a monoid in the strict model is the image of its value at `⟨1⟩`. -/
theorem underlying_monoidModelObject :
    (monoidModelObject n M).underlying =
      (toStrict n).app (op ⦋0⦌) (nerveEquiv.symm ((monoidObject n M).obj (1 : ℕ))) :=
  ComposableArrows.ext₀ rfl

end Monoid


/-! ### Fully dualizable objects in dimension one -/

/-- The elements of a commutative monoid map to the chains in an ordered one. -/
def toOrderedGamma (M : Type u) [CommMonoid M] [Preorder M] [MulLeftMono M] :
    monoidGamma 1 (Additive M) ⟶ orderedGamma M where
  app m :=
    { app := fun k => (SimplicialObject.const (Type u)).map
        (TypeCat.ofHom fun x : Fin m → Additive M =>
        (OrderHom.const _ (MonoidChain.ofList (List.ofFn fun i => (x i).toMul) m) :
          Fin ((k.unop 0).len + 1) →o MonoidChain M m))
      naturality := fun _ _ _ => rfl }
  naturality m k h := by
    apply NatTrans.ext
    funext K
    apply NatTrans.ext
    funext Δ
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine OrderHom.ext _ _ (funext fun _ => MonoidChain.ext_steps fun j => ?_)
    refine (MonoidChain.ofList_ofFn_step _ j).trans ?_
    refine Eq.trans ?_ (MonoidChain.push_step _ _ j).symm
    change Additive.toMul (∑ i : Fin m, if h.hom.toFun i.succ = j.succ
      then (show Fin m → Additive M from x) i else 0) = _
    rw [toMul_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · exact (MonoidChain.ofList_ofFn_step _ i).symm
    · rfl

/-- As an (∞,1)-category the natural numbers with only identity morphisms have `0` as only
fully dualizable object. -/
theorem isFullyDualizable_monoidObject_one_nat_iff (x : Fin 1 → ℕ) :
    IsFullyDualizable (monoidObject 1 ℕ ⋙ ObjectProperty.ι _)
      (show ((monoidObject 1 ℕ).obj (1 : ℕ)).obj.Obj from x) ↔ x 0 = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨y, h1, h2⟩ := (isFullyDualizable_map
      (toOrderedGamma (Multiplicative ℕ) :
        monoidObject 1 ℕ ⋙ ObjectProperty.ι _ ⟶ orderedGamma (Multiplicative ℕ)) h).exists_dual
    have h3 := congrArg Multiplicative.toAdd (le_antisymm h2 h1)
    rw [toAdd_mul, toAdd_one] at h3
    exact (Nat.add_eq_zero_iff.1 h3).1
  · obtain rfl : x = fun _ => 0 := funext fun j => by rw [Subsingleton.elim j 0]; exact h
    have hd : IsFullyDualizable (monoidObject 1 PUnit.{1} ⋙ ObjectProperty.ι _)
        (fun _ => 0 : Fin 1 → PUnit.{1}) :=
      ⟨_, 𝟙 _, _, isSymmetricMonoidal_monoidGamma 1 PUnit.{1},
        (hasDuals_monoidGamma_iff PUnit.{1} 1).2 fun _ => isAddUnit_of_subsingleton _,
        IsEquivalentObj.refl _ _⟩
    exact isFullyDualizable_map (Functor.whiskerRight
      (monoidHom 1 (0 : PUnit.{1} →+ ℕ)) (ObjectProperty.ι _)) hd

/-! ### Examples in the nerve of a two element order -/

section Order

/-- The order `{0 < 1}` in universe `1`. -/
abbrev Two : Type 1 := ULift.{1} (Fin 2)

/-- The vertex `1` of the nerve of `{0 < 1}`. -/
abbrev topVertex : (nerve Two) _⦋0⦌ := nerveEquiv.symm ⟨1⟩

/-- The vertex `0` of the nerve of `{0 < 1}`. -/
abbrev botVertex : (nerve Two) _⦋0⦌ := nerveEquiv.symm ⟨0⟩

/-- The constant diagram at `1` is a symmetric monoidal object of the nerve of `{0 < 1}`. -/
noncomputable def topObject : SymmMonoidalObject (nerve Two) where
  diagram := SSet.const topVertex
  segal := fun m => by
    exact SSet.NerveLimit.exists_limitCone_const (a := (⟨1⟩ : Two))
      (fun _ b => Fin.le_last b.down) (fun i : Fin m => ULift.up i) (nerve.edgeMk (𝟙 _)).edge
      (nerve.edgeMk (𝟙 _)).src_eq (nerve.edgeMk (𝟙 _)).tgt_eq |>.imp fun c hc =>
        ⟨hc.1, hc.2.1, fun β => (hc.2.2 β).trans
          (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))⟩

/-- No symmetric monoidal object of the nerve of `{0 < 1}` has the constant diagram at `0`: the
empty product is `1`. -/
theorem not_exists_diagram_eq_const_bot :
    ¬ ∃ D : SymmMonoidalObject (nerve Two), D.diagram = SSet.const botVertex := by
  rintro ⟨D, hD⟩
  obtain ⟨c, hc, ha, -⟩ := D.segal 0
  have h : (⟨1⟩ : Two) ≤ _ := ((SSet.NerveLimit.isLimitCone_iff_isGLB _ c).1 hc).2 (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨⟨i⟩, -⟩ := exists_eq_app_const k
    exact i.elim0)
  rw [ha, hD] at h
  exact Fin.not_lt.2 (show (1 : Fin 2) ≤ 0 from h) (by decide)

/-- The object of `topObject`, the arrow from `0` to `1`, for the model constant at `0`. -/
theorem nonempty_objectSpace_const_bot (n : ℕ) :
    Nonempty (Δ[0] ⟶ objectSpace (SSet.const botVertex : nerve (InftyNCat.{0} n) ⟶ nerve Two)
      topObject) := by
  let e : (nerve Two).Edge botVertex topVertex :=
    nerve.edgeMk (homOfLE (show (⟨0⟩ : Two) ≤ ⟨1⟩ from (by decide : (0 : Fin 2) ≤ 1)))
  obtain ⟨g, -⟩ := existsUnique_edge_eq
    (SSet.const botVertex : nerve (InftyNCat.{0} n) ⟶ nerve Two) topObject (e.ofEq rfl rfl)
  exact ⟨g⟩

end Order

/-! ### A model in which the space of objects is no set -/

section Labelled

/-- The model with one vertex whose loops are the labels `true` and `false`. -/
abbrev Labelled : SSet.{1} := SSet.labelledEdges (ULift.{1} Bool) ⟨false⟩

/-- The map to the model that is constant at its vertex. -/
abbrev toLabelled (n : ℕ) : nerve (InftyNCat.{0} n) ⟶ Labelled :=
  SSet.const (SSet.labelledEdges.vertex _ _)

/-- The constant diagram is a symmetric monoidal object of the labelled model. -/
noncomputable def labelledObject : SymmMonoidalObject Labelled where
  diagram := SSet.const (SSet.labelledEdges.vertex _ _)
  segal := fun m => by
    simp only [SSet.InitialVertex.const_app_zero]
    obtain ⟨c, hc, ha, hl⟩ := SSet.exists_limitCone_const
      (SSet.labelledEdges.trivialFibrations_toUnit (ULift.{1} Bool) ⟨false⟩)
      (ULift.{1} (Fin m)) (SSet.labelledEdges.vertex _ _)
    exact ⟨c, hc, ha, fun β => (hl _).trans
      (congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => Labelled.map f.op (SSet.labelledEdges.vertex _ _))
        (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i => Subsingleton.elim (α := Fin 1) _ _))))⟩

/-- The labelled model is an ∞-category, and in it the space of objects of `labelledObject` has
two different objects, and every two objects are joined by an edge: it is the ∞-groupoid of the
arrows from the point, not their set. -/
theorem objectSpace_labelled (n : ℕ) :
    SSet.Quasicategory Labelled ∧
      (∃ g g' : Δ[0] ⟶ objectSpace (toLabelled n) labelledObject, g ≠ g') ∧
      ∀ g g' : Δ[0] ⟶ objectSpace (toLabelled n) labelledObject,
        ∃ h : (Δ[0] : SSet.{1}) ⊗ Δ[1] ⟶ objectSpace (toLabelled n) labelledObject,
          SSet.ι₀ ≫ h = g ∧ SSet.ι₁ ≫ h = g' := by
  have hC := SSet.labelledEdges.trivialFibrations_toUnit (ULift.{1} Bool) ⟨false⟩
  refine ⟨?_, ?_, fun g g' => ?_⟩
  · have := SSet.kanComplex_of_trivialFibrations_toUnit hC
    infer_instance
  · have := SSet.labelledEdges.subsingleton_vertex (E := ULift.{1} Bool) (e₀ := ⟨false⟩)
    let e : Bool → SSet.Edge (imagePoint (toLabelled n)) labelledObject.underlying := fun a =>
      (SSet.labelledEdges.loop ⟨a⟩).ofEq (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    obtain ⟨g, hg, -⟩ := existsUnique_edge_eq (toLabelled n) labelledObject (e false)
    obtain ⟨g', hg', -⟩ := existsUnique_edge_eq (toLabelled n) labelledObject (e true)
    refine ⟨g, g', fun h => ?_⟩
    subst h
    have he := congrArg SSet.Edge.edge (hg.symm.trans hg')
    exact Bool.false_ne_true (congrArg ULift.down
      (SSet.labelledEdges.loop_injective (SSet.Edge.ext he)))
  · obtain ⟨h, -, h₀, h₁⟩ := SSet.exists_extension_ends_of_contractible
      (C := objectSpace (toLabelled n) labelledObject)
      (SSet.trivialFibrations_toUnit_homSpace_of_contractible hC _ _)
      (⊥ : (Δ[0] : SSet.{1}).Subcomplex) (fst _ _ ≫ (⊥ : (Δ[0] : SSet.{1}).Subcomplex).ι ≫ g)
      g g' (SSet.Subcomplex.isInitialBot.hom_ext _ _) (SSet.Subcomplex.isInitialBot.hom_ext _ _)
    exact ⟨h, h₀, h₁⟩

end Labelled

/-! ### Mapping spaces -/

/-- Two arrows that are homotopic relative to their ends are joined in the mapping space. -/
theorem exists_homotopy_of_homotopicL {X : SSet.{v}} {x y : X _⦋0⦌}
    {g g' : Δ[0] ⟶ X.mapSpace x y}
    (h : SSet.Truncated.HomotopicL (SSet.mapSpace.edge g).toTruncated
      (SSet.mapSpace.edge g').toTruncated) :
    ∃ h : (Δ[0] : SSet.{v}) ⊗ Δ[1] ⟶ X.mapSpace x y, SSet.ι₀ ≫ h = g ∧ SSet.ι₁ ≫ h = g' := by
  obtain ⟨cs⟩ := h
  let c := SSet.Edge.CompStruct.ofTruncated (X := X) (e₀₁ := SSet.mapSpace.edge g)
    (e₁₂ := SSet.Edge.id y) (e₀₂ := SSet.mapSpace.edge g') cs
  have key : ∀ (i : Fin 3) (r : Δ[1] ⊗ (Δ[0] : SSet.{v}) ⟶ X),
      X.δ i c.simplex =
          SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ r) →
      (SSet.stdSimplex.δ i ▷ Δ[0]) ≫ fst _ _ ≫ SSet.yonedaEquiv.symm c.simplex = r := by
    intro i r hr
    rw [whiskerRight_fst_assoc]
    have hr' : SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm c.simplex =
        lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ r :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hr])
    rw [hr', ← Category.assoc, SSet.fst_comp_lift_id_from, Category.id_comp]
  refine exists_homotopy_of_triangle g g' (fst _ _ ≫ SSet.yonedaEquiv.symm c.simplex)
    (key _ _ c.d₂) (key _ _ c.d₁) (key _ _ ?_)
  rw [c.d₀, ← Category.assoc, lift_snd, SSet.comp_const]
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => X.map f.op y) (Subsingleton.elim _ _)

/-- A map to the nerve of a category sends joined arrows to one morphism. -/
theorem homEquiv_map_edge_eq_of_homotopy {X : SSet.{u}} {E : Type u} [Category.{u} E]
    {x y : X _⦋0⦌} {g g' : Δ[0] ⟶ X.mapSpace x y} (F : X ⟶ nerve E)
    (h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X.mapSpace x y) (h₀ : SSet.ι₀ ≫ h = g)
    (h₁ : SSet.ι₁ ≫ h = g') :
    nerve.homEquiv ((SSet.mapSpace.edge g).map F) =
      nerve.homEquiv ((SSet.mapSpace.edge g').map F) := by
  let k : Δ[1] ⟶ X.mapSpace x y := lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ h
  let k' : Δ[1] ⟶ (nerve E).mapSpace (F.app _ x) (F.app _ y) :=
    SSet.mapSpace.ofArrows (SSet.mapSpace.arrows k ≫ F)
      (by rw [← Category.assoc, SSet.mapSpace.lift_const_zero_comp_arrows, SSet.const_comp])
      (by rw [← Category.assoc, SSet.mapSpace.lift_const_one_comp_arrows, SSet.const_comp])
  have hk : ∀ j : Fin 2, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]) ≫ k' =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ k' := fun j => by
    conv_lhs => rw [SSet.mapSpace.nerve_eq_from_comp k' (SSet.stdSimplex.obj₀Equiv.symm 0)]
    rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  have hend : ∀ (j : Fin 2) (r : Δ[0] ⟶ X.mapSpace x y),
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]) ≫ k = r →
      (SSet.mapSpace.edge r).map F = SSet.mapSpace.edge
        ((SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) : Δ[0] ⟶ Δ[1]) ≫ k') := by
    intro j r hr
    refine SSet.Edge.ext ?_
    change F.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp, SSet.mapSpace.arrows_comp, SSet.mapSpace.arrows_ofArrows, ← hr,
      SSet.mapSpace.arrows_comp]
    simp only [Category.assoc]
  have e₀ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ k = g := by
    rw [← h₀, ← Category.assoc]
    refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [Category.assoc, lift_snd, Category.comp_id, SSet.ι₀_snd]
  have e₁ : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ k = g' := by
    rw [← h₁, ← Category.assoc]
    refine congrArg (· ≫ h) (CartesianMonoidalCategory.hom_ext _ _
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [Category.assoc, lift_snd, Category.comp_id, SSet.ι₁_snd]
  rw [hend 0 g e₀, hend 1 g' e₁, hk 1]

/-! ### Models of (∞,n)-categories -/

section Models

variable {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C} {D : SymmMonoidalObject C}
  {A : InftyNCat.{u} n}

/-- The map that picks an object has that object. -/
theorem pointValue_pick (x : A.obj.Obj) : pointValue (pick x) = x := by
  have h₀ : toZero (zeroIndex n) = 𝟙 (zeroIndex n) := funext fun i => Subsingleton.elim _ _
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm _) = x
  erw [Equiv.apply_symm_apply, h₀, op_id, A.obj.map_id]
  rfl

/-- In a model every object of the underlying category gives a vertex of the space of objects. -/
theorem exists_vertex_pick (hD : D.underlying = L.app (op ⦋0⦌) (nerveEquiv.symm A))
    (x : A.obj.Obj) :
    ∃ g : Δ[0] ⟶ objectSpace L D,
      (SSet.mapSpace.edge g).edge = ((nerve.edgeMk (pick x)).map L).edge :=
  ((existsUnique_edge_eq L D (((nerve.edgeMk (pick x)).map L).ofEq rfl hD.symm)).exists).imp
    fun _ hg => congrArg SSet.Edge.edge hg

open InfinityCat in
/-- In a model joined objects lie in one path component of the core: this holds whenever the
localisation functor extends along `L`. -/
theorem π₀_eq_of_homotopy {F : C ⟶ nerve (levelwiseWeakEquivalences.{u} n).Localization}
    (ψ : functorOfMap (L ≫ F) ≅ (levelwiseWeakEquivalences.{u} n).Q)
    {g g' : Δ[0] ⟶ objectSpace L D} {x y : A.obj.Obj}
    (hg : (SSet.mapSpace.edge g).edge = ((nerve.edgeMk (pick x)).map L).edge)
    (hg' : (SSet.mapSpace.edge g').edge = ((nerve.edgeMk (pick y)).map L).edge)
    (h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ objectSpace L D) (h₀ : SSet.ι₀ ≫ h = g)
    (h₁ : SSet.ι₁ ≫ h = g') :
    SSet.π₀.mk (X := A.obj.obj (op (zeroIndex n))) x = SSet.π₀.mk y := by
  have key : ∀ (r : Δ[0] ⟶ objectSpace L D) (z : A.obj.Obj),
      (SSet.mapSpace.edge r).edge = ((nerve.edgeMk (pick z)).map L).edge →
      Arrow.mk (nerve.homEquiv ((SSet.mapSpace.edge r).map F)) =
        Arrow.mk ((functorOfMap (L ≫ F)).map (pick z)) := fun r z hr =>
    arrowMk_homEquiv_eq_of_edge_eq _ _ (congrArg (F.app (op ⦋1⦌)) hr)
  have hF := ((key g x hg).symm.trans
    (congrArg Arrow.mk (homEquiv_map_edge_eq_of_homotopy F h h₀ h₁))).trans (key g' y hg')
  have hQ : (levelwiseWeakEquivalences.{u} n).Q.map (pick x) =
      (levelwiseWeakEquivalences.{u} n).Q.map (pick y) := by
    rw [← NatIso.naturality_1 ψ (pick x), ← NatIso.naturality_1 ψ (pick y),
      Arrow.mk_injective _ _ hF]
  have := (Q_map_eq_iff_π₀_of_point (pick x) (pick y)).1 hQ
  rwa [pointValue_pick, pointValue_pick] at this

/-- In a localisation at the levelwise weak equivalences every object is joined to the image of
an object of the underlying (∞,n)-category. -/
theorem exists_homotopy_pick [SSet.Quasicategory C]
    (hL : SSet.IsLocalizationAt (fun e => levelwiseWeakEquivalences.{u} n
      (e : ComposableArrows (InftyNCat.{u} n) 1).hom) L)
    (hD : D.underlying = L.app (op ⦋0⦌) (nerveEquiv.symm A)) (g : Δ[0] ⟶ objectSpace L D) :
    ∃ (x : A.obj.Obj) (g' : Δ[0] ⟶ objectSpace L D),
      (SSet.mapSpace.edge g').edge = ((nerve.edgeMk (pick x)).map L).edge ∧
        ∃ h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ objectSpace L D,
          SSet.ι₀ ≫ h = g' ∧ SSet.ι₁ ≫ h = g := by
  obtain ⟨p, hp⟩ := InfinityCat.exists_homotopicL_of_surjective hL
    (fun φ => exists_Q_map_eq_of_point φ) ((SSet.mapSpace.edge g).ofEq rfl hD)
  obtain ⟨x, rfl⟩ := (pick_bijective A).2 p
  obtain ⟨g', hg'⟩ := exists_vertex_pick hD x
  refine ⟨x, g', hg', exists_homotopy_of_homotopicL ?_⟩
  obtain ⟨cs⟩ := hp
  exact ⟨{ simplex := cs.simplex
           d₂ := cs.d₂.trans hg'.symm
           d₀ := cs.d₀.trans (congrArg (fun z => (SSet.Edge.id z).edge) hD.symm)
           d₁ := cs.d₁ }⟩

/-- In a localisation at the levelwise weak equivalences the objects that come from two objects
of the underlying (∞,n)-category are joined exactly when these lie in one path component: the
space of objects has the path components of the core. -/
theorem exists_homotopy_iff_π₀_eq [SSet.Quasicategory C]
    (hL : SSet.IsLocalizationAt (fun e => levelwiseWeakEquivalences.{u} n
      (e : ComposableArrows (InftyNCat.{u} n) 1).hom) L)
    (hD : D.underlying = L.app (op ⦋0⦌) (nerveEquiv.symm A))
    {g g' : Δ[0] ⟶ objectSpace L D} {x y : A.obj.Obj}
    (hg : (SSet.mapSpace.edge g).edge = ((nerve.edgeMk (pick x)).map L).edge)
    (hg' : (SSet.mapSpace.edge g').edge = ((nerve.edgeMk (pick y)).map L).edge) :
    (∃ h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ objectSpace L D,
        SSet.ι₀ ≫ h = g ∧ SSet.ι₁ ≫ h = g') ↔
      SSet.π₀.mk (X := A.obj.obj (op (zeroIndex n))) x = SSet.π₀.mk y := by
  refine ⟨fun ⟨h, h₀, h₁⟩ => ?_, fun h => exists_homotopy_of_homotopicL ?_⟩
  · obtain ⟨F, ⟨ψ⟩⟩ := InfinityCat.exists_extension_of_isLocalizationAt hL
      (levelwiseWeakEquivalences.{u} n).Q
      (fun _ _ _ hf => Localization.inverts _ (levelwiseWeakEquivalences.{u} n) _ hf)
    exact π₀_eq_of_homotopy ψ hg hg' h h₀ h₁
  · obtain ⟨cs⟩ := InfinityCat.homotopicL_of_Q_map_eq hL
      ((Q_map_eq_iff_π₀_of_point (pick x) (pick y)).2 (by rwa [pointValue_pick, pointValue_pick]))
    exact ⟨{ simplex := cs.simplex
             d₂ := cs.d₂.trans hg.symm
             d₀ := cs.d₀.trans (congrArg (fun z => (SSet.Edge.id z).edge) hD.symm)
             d₁ := cs.d₁.trans hg'.symm }⟩

/-- The underlying object of the image of a `Γ`-object is the image of its value at `⟨1⟩`. -/
theorem underlying_eq_of_diagram_eq {B : SegalGamma ⥤ InftyNCat.{u} n}
    (hD : D.diagram = imageDiagram L B) :
    D.underlying = L.app (op ⦋0⦌) (nerveEquiv.symm (B.obj (1 : ℕ))) :=
  (congrArg (fun P : SegalGamma.liftedNerve.{u + 1} ⟶ C =>
      P.app (op ⦋0⦌) (SegalGamma.vertex (1 : ℕ))) hD).trans
    (congrArg (L.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))

/-- In an ∞-category two arrows named by one morphism of the homotopy category are joined. -/
theorem exists_homotopy_of_homMk_eq [SSet.Quasicategory C] {g g' : Δ[0] ⟶ objectSpace L D}
    (h : SSet.Truncated.HomotopyCategory.homMk (SSet.mapSpace.edge g).toTruncated =
      SSet.Truncated.HomotopyCategory.homMk (SSet.mapSpace.edge g').toTruncated) :
    ∃ h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ objectSpace L D,
      SSet.ι₀ ≫ h = g ∧ SSet.ι₁ ≫ h = g' :=
  exists_homotopy_of_homotopicL (InfinityCat.homotopicL_of_homMk_eq h)

open InfinityCat in
/-- A transformation formed in a model gives a natural transformation in the homotopy category of
(∞,n)-categories, which follows each 2-simplex over its components: the third edge need only have
the image of `q` there. -/
theorem exists_natTrans_of_transformation
    {F : C ⟶ nerve (levelwiseWeakEquivalences.{u} n).Localization}
    (ψ : functorOfMap (L ≫ F) ≅ (levelwiseWeakEquivalences.{u} n).Q)
    {B B' : SegalGamma ⥤ InftyNCat.{u} n} (H : SegalGamma.liftedNerve.{u + 1} ⊗ Δ[1] ⟶ C)
    (h₀ : SSet.ι₀ ≫ H = imageDiagram L B) (h₁ : SSet.ι₁ ≫ H = imageDiagram L B') :
    ∃ θ : B ⋙ (levelwiseWeakEquivalences.{u} n).Q ⟶ B' ⋙ (levelwiseWeakEquivalences.{u} n).Q,
      ∀ (P : InftyNCat.{u} n) (p : P ⟶ B.obj (1 : ℕ)) (q : P ⟶ B'.obj (1 : ℕ)) (σ : C _⦋2⦌)
        (e : C.Edge (L.app (op ⦋0⦌) (nerveEquiv.symm P))
          (L.app (op ⦋0⦌) (nerveEquiv.symm (B'.obj (1 : ℕ))))),
        C.δ 2 σ = ((nerve.edgeMk p).map L).edge →
        C.δ 0 σ = SSet.yonedaEquiv
          (lift (SSet.const (SegalGamma.vertex (1 : ℕ))) (𝟙 Δ[1]) ≫ H) →
        C.δ 1 σ = e.edge →
        nerve.homEquiv (e.map F) = nerve.homEquiv (((nerve.edgeMk q).map L).map F) →
        (levelwiseWeakEquivalences.{u} n).Q.map p ≫ θ.app (1 : ℕ) =
          (levelwiseWeakEquivalences.{u} n).Q.map q := by
  let P₀ := functorOfMap (L ≫ F)
  have h₀' : SSet.ι₀ ≫ H ≫ F = gammaNerveMap B ≫ L ≫ F := by
    rw [← Category.assoc, h₀, Category.assoc]
  have h₁' : SSet.ι₁ ≫ H ≫ F = gammaNerveMap B' ≫ L ≫ F := by
    rw [← Category.assoc, h₁, Category.assoc]
  have hobj : ∀ (G : SegalGamma ⥤ InftyNCat.{u} n) (m : SegalGamma),
      nerveEquiv ((gammaNerveMap G ≫ L ≫ F).app (op ⦋0⦌) (SegalGamma.vertex m)) =
        P₀.obj (G.obj m) := fun G m =>
    congrArg (fun z => nerveEquiv ((L ≫ F).app (op ⦋0⦌) z)) (ComposableArrows.ext₀ rfl)
  let c : ∀ m : SegalGamma, P₀.obj (B.obj m) ⟶ P₀.obj (B'.obj m) := fun m =>
    eqToHom (hobj B m).symm ≫
      nerve.homEquiv (componentEdge (H ≫ F) h₀' h₁' (SegalGamma.vertex m)) ≫ eqToHom (hobj B' m)
  have hc : ∀ m, Arrow.mk (nerve.homEquiv (componentEdge (H ≫ F) h₀' h₁' (SegalGamma.vertex m))) =
      Arrow.mk (c m) := fun m => (arrowMk_eqToHom_comp _ _ _).symm
  have hG : ∀ (G : SegalGamma ⥤ InftyNCat.{u} n) {m m' : SegalGamma} (f : m ⟶ m'),
      Arrow.mk (nerve.homEquiv ((nerve.edgeMk (AsSmall.up.map f)).map
        (gammaNerveMap G ≫ L ≫ F))) = Arrow.mk (P₀.map (G.map f)) := fun G m m' f =>
    arrowMk_homEquiv_eq_of_edge_eq _ _ (congrArg ((L ≫ F).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  let θ : B ⋙ P₀ ⟶ B' ⋙ P₀ :=
    { app := c
      naturality := fun m m' f => comp_eq_comp_of_arrowMk (hG B f) (hc m') (hc m) (hG B' f)
        (homEquiv_map_comp_componentEdge (H ≫ F) h₀' h₁' (nerve.edgeMk (AsSmall.up.map f))) }
  refine ⟨Functor.whiskerLeft B ψ.inv ≫ θ ≫ Functor.whiskerLeft B' ψ.hom,
      fun P p q σ e h2 h0 h1 he => ?_⟩
  have hσ : P₀.map p ≫ θ.app (1 : ℕ) = P₀.map q := by
    let e₀₁ : (nerve _).Edge ((L ≫ F).app (op ⦋0⦌) (nerveEquiv.symm P))
        ((L ≫ F).app (op ⦋0⦌) (nerveEquiv.symm (B.obj (1 : ℕ)))) := (nerve.edgeMk p).map (L ≫ F)
    let e₁₂ : (nerve _).Edge ((L ≫ F).app (op ⦋0⦌) (nerveEquiv.symm (B.obj (1 : ℕ))))
        ((L ≫ F).app (op ⦋0⦌) (nerveEquiv.symm (B'.obj (1 : ℕ)))) :=
      (componentEdge (H ≫ F) h₀' h₁' (SegalGamma.vertex (1 : ℕ))).ofEq
        (congrArg ((L ≫ F).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
        (congrArg ((L ≫ F).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
    have hs := nerve.homEquiv_comp (SSet.Edge.CompStruct.mk (e₀₁ := e₀₁) (e₁₂ := e₁₂)
      (e₀₂ := e.map F) (F.app _ σ)
      ((SSet.δ_naturality_apply F _ _).symm.trans (congrArg (F.app (op ⦋1⦌)) h2))
      (((SSet.δ_naturality_apply F _ _).symm.trans (congrArg (F.app (op ⦋1⦌)) h0)).trans
        ((component_comp H F _).symm.trans (component_eq_app_σ (H ≫ F) _)))
      ((SSet.δ_naturality_apply F _ _).symm.trans (congrArg (F.app (op ⦋1⦌)) h1)))
    refine Eq.trans (congrArg (P₀.map p ≫ ·) ?_) (hs.trans he)
    exact Arrow.mk_injective _ _ ((hc _).symm.trans (arrowMk_homEquiv_eq_of_edge_eq _ _ rfl))
  rw [← NatIso.naturality_1 ψ p, ← NatIso.naturality_1 ψ q]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  exact congrArg (ψ.inv.app P ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ψ.hom.app (B'.obj (1 : ℕ))) hσ))

/-- For a symmetric monoidal object that is the image of one with discrete levels, the fully
dualizable objects in every model are exactly the images of its fully dualizable objects:
whatever presentation witnesses membership, it maps to this one. -/
theorem mem_fullyDualizableSpace_iff_of_discrete (hLm : IsModel L)
    (B : SegalGamma ⥤ InftyNCat.{u} n) (hD : D.diagram = imageDiagram L B)
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hdisc : ∀ m, IsIso ((NUpleSimplicialSpace.toComponents n).app (B.obj m).obj))
    (x : (B.obj (1 : ℕ)).obj.Obj) (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge =
      ((nerve.edgeMk (pick x)).map L).edge) :
    v ∈ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) ↔
      IsFullyDualizable (B ⋙ ObjectProperty.ι _) x := by
  refine ⟨fun h => ?_, fun h => mem_fullyDualizableSpace_of_image _ D hLm B hD hB x h v hv⟩
  obtain ⟨D', H, x', σ, -, h₀, h₁, hx', hσ₂, hσ₀, hσ₁⟩ :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 h
  obtain ⟨hC, hL⟩ := isModel_iff.1 hLm
  obtain ⟨F, ⟨ψ⟩⟩ := InfinityCat.exists_extension_of_isLocalizationAt hL
    (levelwiseWeakEquivalences.{u} n).Q
    (fun _ _ _ hf => Localization.inverts _ (levelwiseWeakEquivalences.{u} n) _ hf)
  obtain ⟨θ, hθ⟩ := exists_natTrans_of_transformation ψ H h₀ (h₁.trans hD)
  have key := hθ _ (pick x') (pick x) σ ((nerve.edgeMk (pick x)).map L) hσ₂ hσ₀ (hσ₁.trans hv) rfl
  choose η hη using fun m : SegalGamma =>
    @InftyNCat.surjective_Q_map _ (D'.obj m) (B.obj m) (hdisc m) (θ.app m)
  let η' : D' ⟶ B :=
    { app := η
      naturality := fun m m' f => @InftyNCat.injective_Q_map _ _ _ (hdisc m') _ _ (by
        simp only [CategoryTheory.Functor.map_comp]
        simp only [hη]
        exact θ.naturality f) }
  have hc : pick x' ≫ η'.app (1 : ℕ) = pick x := by
    refine @InftyNCat.injective_Q_map _ _ _ (hdisc (1 : ℕ)) _ _ ?_
    simp only [CategoryTheory.Functor.map_comp]
    exact (congrArg (_ ≫ ·) (hη (1 : ℕ))).trans key
  rw [pick_comp] at hc
  rw [← (pick_bijective _).1 hc]
  exact isFullyDualizable_map (Functor.whiskerRight η' (ObjectProperty.ι _)) hx'

/-- When a symmetric monoidal (∞,n)-category has duals, all its objects are fully dualizable in
every model. -/
theorem fullyDualizableSpace_eq_top_of_hasDuals (hLm : IsModel L)
    (B : SegalGamma ⥤ InftyNCat.{u} n) (hD : D.diagram = imageDiagram L B)
    (hB : IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _))
    (hd : HasDuals (B ⋙ ObjectProperty.ι _)) : fullyDualizableSpace L hLm D = ⊤ := by
  obtain ⟨_, hL⟩ := isModel_iff.1 hLm
  have hD₁ := underlying_eq_of_diagram_eq hD
  refine top_unique fun Δ s _ => (mem_fullyDualizableSpace_iff L D hLm s).2 fun w =>
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ?_
  obtain ⟨p, ⟨cs⟩⟩ := InfinityCat.exists_homotopicL_of_surjective hL
    (fun φ => exists_Q_map_eq_of_point φ)
    ((SSet.mapSpace.edge (SSet.yonedaEquiv.symm ((objectSpace L D).map w.op s))).ofEq rfl hD₁)
  obtain ⟨x, rfl⟩ := (pick_bijective _).2 p
  refine ⟨B, fst _ _ ≫ D.diagram, x, cs.simplex, hB, ?_, rfl,
    ⟨_, 𝟙 _, x, hB.1, hd, IsEquivalentObj.refl _ _⟩, cs.d₂, ?_, cs.d₁⟩
  · rw [← hD]
    rfl
  · rw [InfinityCat.component_fst_comp]
    exact cs.d₀.trans (congrArg (fun z => (SSet.Edge.id z).edge) hD₁.symm)

end Models

/-! ### The homotopy category model -/

section HomotopyCategory

variable (n : ℕ)

open InfinityCat in
/-- The model given by the homotopy category extends the localisation functor. -/
theorem nonempty_iso_toHomotopyCategory :
    Nonempty (functorOfMap (toHomotopyCategory.{u} n ≫
      𝟙 (nerve (levelwiseWeakEquivalences.{u} n).Localization)) ≅
        (levelwiseWeakEquivalences.{u} n).Q) := by
  refine ⟨NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => ?_⟩
  obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (show Arrow.mk ((functorOfMap
      (toHomotopyCategory.{u} n ≫ 𝟙 (nerve (levelwiseWeakEquivalences.{u} n).Localization))).map f)
      = Arrow.mk ((levelwiseWeakEquivalences.{u} n).Q.map f) from
    (arrowMk_homEquiv_eq_of_edge_eq ((nerve.edgeMk f).map _)
      (nerve.edgeMk ((levelwiseWeakEquivalences.{u} n).Q.map f)) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)).trans
      (congrArg Arrow.mk (nerve.homEquiv_edgeMk _)))
  exact (Category.comp_id _).trans
    ((h.trans ((Category.id_comp _).trans (Category.comp_id _))).trans (Category.id_comp _).symm)

/-- In the model given by the homotopy category every object is an object of the underlying
(∞,n)-category, and two of these give one vertex exactly when they lie in one path component:
the space of objects is the set of path components of the core, not the set of objects. -/
theorem objectSpace_toHomotopyCategory
    (D : SymmMonoidalObject (nerve (levelwiseWeakEquivalences.{u} n).Localization))
    {A : InftyNCat.{u} n}
    (hD : D.underlying = (toHomotopyCategory n).app (op ⦋0⦌) (nerveEquiv.symm A)) :
    (∀ g : Δ[0] ⟶ objectSpace (toHomotopyCategory n) D, ∃ x : A.obj.Obj,
      (SSet.mapSpace.edge g).edge =
        ((nerve.edgeMk (pick x)).map (toHomotopyCategory n)).edge) ∧
    ∀ (g g' : Δ[0] ⟶ objectSpace (toHomotopyCategory n) D) (x y : A.obj.Obj),
      (SSet.mapSpace.edge g).edge = ((nerve.edgeMk (pick x)).map (toHomotopyCategory n)).edge →
      (SSet.mapSpace.edge g').edge = ((nerve.edgeMk (pick y)).map (toHomotopyCategory n)).edge →
      (g = g' ↔ SSet.π₀.mk (X := A.obj.obj (op (zeroIndex n))) x = SSet.π₀.mk y) := by
  have hmap : ∀ z : A.obj.Obj, ((nerve.edgeMk (pick z)).map (toHomotopyCategory n)).edge =
      ComposableArrows.mk₁ ((levelwiseWeakEquivalences.{u} n).Q.map (pick z)) := fun z =>
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨fun g => ?_, fun g g' x y hg hg' => ⟨fun h => ?_, fun h => ?_⟩⟩
  · let e := (SSet.mapSpace.edge g).ofEq rfl hD
    obtain ⟨p, hp⟩ := exists_Q_map_eq_of_point (A := A) (nerve.homEquiv e)
    obtain ⟨x, rfl⟩ := (pick_bijective A).2 p
    refine ⟨x, Eq.trans ?_ (hmap x).symm⟩
    rw [hp]
    exact ((nerve.mk₁_homEquiv_apply e).trans (ComposableArrows.mk₁_hom _)).symm
  · subst h
    have h' := Arrow.mk_injective _ _ (ComposableArrows.arrowEquiv.symm.injective
      (a₁ := Arrow.mk _) (a₂ := Arrow.mk _)
          ((hmap x).symm.trans (hg.symm.trans (hg'.trans (hmap y)))))
    have := (Q_map_eq_iff_π₀_of_point (pick x) (pick y)).1 h'
    rwa [pointValue_pick, pointValue_pick] at this
  · have h' := (Q_map_eq_iff_π₀_of_point (pick x) (pick y)).2
      (by rwa [pointValue_pick, pointValue_pick])
    refine SSet.mapSpace.edge_bijective.1 (SSet.Edge.ext ?_)
    rw [hg, hg', hmap, hmap, h']

/-- The constant `Γ`-object at the contractible ∞-groupoid with two objects. -/
noncomputable def contractibleObject : SegalGamma ⥤ InftyNCat.{u} n :=
  (Functor.const SegalGamma).obj
    ⟨NUpleSimplicialSpace.const n (nerve (Codiscrete (ULift.{u} Bool))),
      haveI := kanComplex_nerve_codiscrete (ULift.{u} Bool)
      isCompleteNFoldSegal_const_of_kanComplex n _⟩

/-- The constant `Γ`-object at a contractible space is symmetric monoidal. -/
theorem isSymmetricMonoidalComplete_contractibleObject :
    IsSymmetricMonoidalComplete (contractibleObject.{u} n ⋙ ObjectProperty.ι _) :=
  ⟨⟨fun m => ((contractibleObject n).obj m).property.1, fun _ _ =>
      isWeakEquivalence_pi_lift_id_of_homotopy _ (SSet.stdSimplex.isTerminalObj₀.from _)
        (nerveCodiscreteContraction (ULift.{u} Bool) ⟨false⟩ _)⟩,
    fun m => ((contractibleObject n).obj m).property⟩

/-- Isomorphic different objects are one object: the two objects of the contractible ∞-groupoid
give one vertex of the space of objects of the model given by the homotopy category. -/
theorem exists_ne_objects_one_vertex :
    ∃ D : SymmMonoidalObject (nerve (levelwiseWeakEquivalences.{u} n).Localization),
      D.diagram = imageDiagram (toHomotopyCategory n) (contractibleObject n) ∧
      (∃ x y : ((contractibleObject.{u} n).obj (1 : ℕ)).obj.Obj, x ≠ y) ∧
      Nonempty (Δ[0] ⟶ objectSpace (toHomotopyCategory n) D) ∧
      ∀ g g' : Δ[0] ⟶ objectSpace (toHomotopyCategory n) D, g = g' := by
  obtain ⟨D, hD⟩ := (exists_diagram_eq_imageDiagram_toHomotopyCategory_iff _).2
    (isSymmetricMonoidalComplete_contractibleObject.{u} n)
  have hU := underlying_eq_of_diagram_eq hD
  obtain ⟨h₁, h₂⟩ := objectSpace_toHomotopyCategory n D hU
  refine ⟨D, hD, ⟨nerveEquiv.symm ⟨⟨false⟩⟩, nerveEquiv.symm ⟨⟨true⟩⟩, fun h =>
    Bool.false_ne_true (congrArg (fun F => (F.obj 0).as.down) h)⟩,
    (exists_vertex_pick hU (nerveEquiv.symm ⟨⟨false⟩⟩)).nonempty, fun g g' => ?_⟩
  obtain ⟨x, hx⟩ := h₁ g
  obtain ⟨y, hy⟩ := h₁ g'
  exact (h₂ g g' x y hx hy).2 (π₀_mk_eq_nerve_codiscrete _ x y)

/-- In dimension one, in every model, the object `x` of the natural numbers is fully dualizable
exactly when it is `0`. -/
theorem mem_fullyDualizableSpace_nat_iff {C : SSet.{1}} {L : nerve (InftyNCat.{0} 1) ⟶ C}
    (hLm : IsModel L) (D : SymmMonoidalObject C)
    (hD : D.diagram = imageDiagram L (monoidObject 1 ℕ))
    (x : Fin 1 → ℕ) (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge =
      ((nerve.edgeMk (pick (A := (monoidObject 1 ℕ).obj (1 : ℕ)) x)).map L).edge) :
    v ∈ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) ↔ x 0 = 0 :=
  (mem_fullyDualizableSpace_iff_of_discrete hLm (monoidObject 1 ℕ) hD
    (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 1 ℕ)
    (fun _ => NUpleSimplicialSpace.isIso_toComponents_app _
      fun _ => isIso_toComponentsSSet_app_discrete _) x v hv).trans
    (isFullyDualizable_monoidObject_one_nat_iff x)

/-- There is a model in which the natural numbers have a fully dualizable object and an object
of an image of a symmetric monoidal complete n-fold Segal space that is not fully dualizable:
`0` and `1`. -/
theorem exists_model_mem_and_not_mem_nat :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} 1) ⟶ C) (hLm : IsModel L)
      (B : SegalGamma ⥤ InftyNCat.{0} 1) (D : SymmMonoidalObject C)
      (x : (B.obj (1 : ℕ)).obj.Obj) (v w : (objectSpace L D) _⦋0⦌),
      D.diagram = imageDiagram L B ∧ IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _) ∧
        (SSet.mapSpace.edge (SSet.yonedaEquiv.symm w)).edge =
          ((nerve.edgeMk (pick x)).map L).edge ∧
        v ∈ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) ∧
        w ∉ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) := by
  obtain ⟨C, L, hLm⟩ := exists_isModel.{0} 1
  have hB := GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 1 ℕ
  obtain ⟨D, hD⟩ := exists_symmMonoidalObject hLm (monoidObject 1 ℕ) hB
  obtain ⟨g, hg⟩ := exists_vertex_pick (underlying_eq_of_diagram_eq hD) (fun _ => (0 : ℕ))
  obtain ⟨g', hg'⟩ := exists_vertex_pick (underlying_eq_of_diagram_eq hD) (fun _ => (1 : ℕ))
  have hv := (congrArg (fun k => (SSet.mapSpace.edge k).edge)
    (Equiv.symm_apply_apply SSet.yonedaEquiv g)).trans hg
  have hw := (congrArg (fun k => (SSet.mapSpace.edge k).edge)
    (Equiv.symm_apply_apply SSet.yonedaEquiv g')).trans hg'
  exact ⟨C, L, hLm, monoidObject 1 ℕ, D, _, SSet.yonedaEquiv g, SSet.yonedaEquiv g', hD, hB, hw,
    (mem_fullyDualizableSpace_nat_iff hLm D hD _ _ hv).2 rfl,
    fun h => one_ne_zero ((mem_fullyDualizableSpace_nat_iff hLm D hD _ _ hw).1 h)⟩

/-- The identity is no model: some levelwise weak equivalence is not invertible. -/
theorem not_isModel_id : ¬ IsModel (𝟙 (nerve (InftyNCat.{u} n))) := by
  intro h
  let p := fun β : Fin 0 => (contractibleObject.{u} n).map (SegalGamma.segalMorphism 0 β)
  have hw : levelwiseWeakEquivalences n (Pi.lift p) := (levelwiseWeakEquivalences_pi_lift_iff _).2
    ((isSymmetricMonoidalComplete_contractibleObject.{u} n).1.2 0)
  obtain ⟨i⟩ := (isModel_iff.1 h).2.1 (nerve.edgeMk (Pi.lift p)).edge hw
  have hp : IsIso (Pi.lift p) := by
    have h₁ := nerve.homEquiv_comp i.homInvId
    have h₂ := nerve.homEquiv_comp i.invHomId
    have hi : IsIso (nerve.homEquiv (SSet.Edge.mk (X := nerve (InftyNCat.{u} n))
        (nerve.edgeMk (Pi.lift p)).edge rfl rfl)) :=
      ⟨⟨_, h₁.trans (nerve.homEquiv_id _), h₂.trans (nerve.homEquiv_id _)⟩⟩
    exact ((MorphismProperty.isomorphisms (InftyNCat.{u} n)).arrow_mk_iso_iff (eqToIso
      (arrowMk_homEquiv_of_edge_eq_mk₁ _ (Pi.lift p) rfl))).1 hi
  have hpick : ∀ x y : ((contractibleObject.{u} n).obj (0 : ℕ)).obj.Obj, x = y := fun x y =>
    (pick_bijective _).1 ((cancel_mono (Pi.lift p)).1 (Pi.hom_ext _ _ fun β => β.elim0))
  exact Bool.false_ne_true (congrArg (fun F => (F.obj 0).as.down)
    (hpick (nerveEquiv.symm ⟨⟨false⟩⟩) (nerveEquiv.symm ⟨⟨true⟩⟩)))

end HomotopyCategory

/-! ### The line and the zero space -/

section ZeroLine

/-- The category of the line and the zero space as a `Γ`-object of complete Segal spaces. -/
def zeroLineObject : SegalGamma ⥤ InftyNCat.{0} 1 :=
  ObjectProperty.lift _ zeroLineGamma isSymmetricMonoidalComplete_zeroLineGamma.2

/-- The category of the line and the zero space with identity 2-morphisms added as a `Γ`-object of
complete 2-fold Segal spaces. -/
def zeroLineTwoObject : SegalGamma ⥤ InftyNCat.{0} 2 :=
  ObjectProperty.lift _ (zeroLineGamma ⋙ NUpleSimplicialSpace.extensionFunctor 1)
    isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor.2

/-- The zero space is not invertible: a tensor product with it is the zero space. -/
theorem not_isInvertibleObj_zeroPoint :
    ¬ IsInvertibleObj zeroLineGamma (zeroLineNerve.zeroPoint 1) := by
  rintro ⟨y, p, e, h0, -, hf⟩
  have h0' := isLine_eq_of_isEquivalentObj_zeroLineGamma h0
  have hf' := isLine_eq_of_isEquivalentObj_zeroLineGamma hf
  let c : MonoidChain (ZeroLineChain 0) 2 := p
  have hseg : zeroLineNerve.isLine
      (NUpleSimplicialSpace.objMap (zeroLineGamma.map (SegalGamma.segalMorphism 2 0)) p) 0 1 =
        (c.1 0 1).val 0 0 :=
    congrArg (fun d : ZeroLineChain 0 => d.val 0 0) (MonoidChain.push_segalMorphism (0 : Fin 2) c)
  have hfold : zeroLineNerve.isLine
      (NUpleSimplicialSpace.objMap (zeroLineGamma.map TensorCat.foldMorphism) p) 0 1 =
      ((c.1 0 1).val 0 0 && (c.1 1 2).val 0 0) := by
    refine congrArg (fun d : ZeroLineChain 0 => d.val 0 0)
      ((MonoidChain.push_step _ c (0 : Fin 1)).trans ?_) (a₂ := c.1 0 1 * c.1 1 2)
    rw [Fin.prod_univ_two]
    rfl
  have hunit : zeroLineNerve.isLine
      (NUpleSimplicialSpace.objMap (zeroLineGamma.map TensorCat.unitMorphism) e) 0 1 = true := by
    refine congrArg (fun d : ZeroLineChain 0 => d.val 0 0)
      ((MonoidChain.push_step _ (show MonoidChain (ZeroLineChain 0) 0 from e) (0 : Fin 1)).trans ?_)
      (a₂ := 1)
    simp
  have hz : (c.1 0 1).val 0 0 = false := hseg.symm.trans (h0'.trans rfl)
  rw [hfold, hunit, hz] at hf'
  exact Bool.false_ne_true hf'

/-- In every model the zero space is a fully dualizable object of the category of the line and the
zero space; it is not invertible. -/
theorem mem_fullyDualizableSpace_zeroPoint {C : SSet.{1}} {L : nerve (InftyNCat.{0} 1) ⟶ C}
    (hLm : IsModel L) (D : SymmMonoidalObject C) (hD : D.diagram = imageDiagram L zeroLineObject)
    (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge =
      ((nerve.edgeMk (pick (A := zeroLineObject.obj (1 : ℕ)) (zeroLineNerve.zeroPoint 1))).map
        L).edge) :
    v ∈ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) ∧
      ¬ IsInvertibleObj zeroLineGamma (zeroLineNerve.zeroPoint 1) :=
  ⟨mem_fullyDualizableSpace_of_image L D hLm zeroLineObject hD
    isSymmetricMonoidalComplete_zeroLineGamma _ (isFullyDualizable_zeroLineGamma _) v hv,
    not_isInvertibleObj_zeroPoint⟩

/-- A dual is not enough: in no model is the zero space, which has a dual, a fully dualizable
object of the category of the line and the zero space with identity 2-morphisms added. -/
theorem not_mem_fullyDualizableSpace_zeroPoint {C : SSet.{1}} {L : nerve (InftyNCat.{0} 2) ⟶ C}
    (hLm : IsModel L) (D : SymmMonoidalObject C)
    (hD : D.diagram = imageDiagram L zeroLineTwoObject) (v : (objectSpace L D) _⦋0⦌)
    (hv : (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge =
      ((nerve.edgeMk (pick (A := zeroLineTwoObject.obj (1 : ℕ)) (zeroLineNerve.zeroPoint 1))).map
        L).edge) :
    v ∉ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) ∧
      IsFullyDualizable zeroLineGamma (zeroLineNerve.zeroPoint 1) := by
  refine ⟨fun h => not_isFullyDualizable_extension_zeroLineGamma_zeroPoint ?_,
    isFullyDualizable_zeroLineGamma _⟩
  exact (mem_fullyDualizableSpace_iff_of_discrete hLm zeroLineTwoObject hD
    isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor
    (fun _ => NUpleSimplicialSpace.isIso_toComponents_app _
      fun _ => isIso_toComponentsSSet_app_discrete _) _ v hv).1 h

/-- Both occur: there are models in which the zero space is a fully dualizable object that is not
invertible and, a dimension up, an object with a dual that is not fully dualizable. -/
theorem exists_models_zeroPoint :
    (∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} 1) ⟶ C) (hLm : IsModel L)
      (D : SymmMonoidalObject C) (v : (objectSpace L D) _⦋0⦌),
      D.diagram = imageDiagram L zeroLineObject ∧
        (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge = ((nerve.edgeMk
          (pick (A := zeroLineObject.obj (1 : ℕ)) (zeroLineNerve.zeroPoint 1))).map L).edge ∧
        v ∈ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌)) ∧
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} 2) ⟶ C) (hLm : IsModel L)
      (D : SymmMonoidalObject C) (v : (objectSpace L D) _⦋0⦌),
      D.diagram = imageDiagram L zeroLineTwoObject ∧
        (SSet.mapSpace.edge (SSet.yonedaEquiv.symm v)).edge = ((nerve.edgeMk
          (pick (A := zeroLineTwoObject.obj (1 : ℕ)) (zeroLineNerve.zeroPoint 1))).map L).edge ∧
        v ∉ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) := by
  obtain ⟨C, L, hLm⟩ := exists_isModel.{0} 1
  obtain ⟨C', L', hLm'⟩ := exists_isModel.{0} 2
  obtain ⟨D, hD⟩ := exists_symmMonoidalObject hLm zeroLineObject
    isSymmetricMonoidalComplete_zeroLineGamma
  obtain ⟨D', hD'⟩ := exists_symmMonoidalObject hLm' zeroLineTwoObject
    isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor
  obtain ⟨g, hg⟩ := exists_vertex_pick (underlying_eq_of_diagram_eq hD)
    (zeroLineNerve.zeroPoint 1)
  obtain ⟨g', hg'⟩ := exists_vertex_pick (underlying_eq_of_diagram_eq hD')
    (zeroLineNerve.zeroPoint 1)
  have hv := (congrArg (fun k => (SSet.mapSpace.edge k).edge)
    (Equiv.symm_apply_apply SSet.yonedaEquiv g)).trans hg
  have hv' := (congrArg (fun k => (SSet.mapSpace.edge k).edge)
    (Equiv.symm_apply_apply SSet.yonedaEquiv g')).trans hg'
  exact ⟨⟨C, L, hLm, D, _, hD, hv, (mem_fullyDualizableSpace_zeroPoint hLm D hD _ hv).1⟩,
    ⟨C', L', hLm', D', _, hD', hv', (not_mem_fullyDualizableSpace_zeroPoint hLm' D' hD' _ hv').1⟩⟩

end ZeroLine

/-! ### Evaluation in models -/

section EvaluationModels

variable {n : ℕ} {C : SSet.{u + 1}} {L : nerve (InftyNCat.{u} n) ⟶ C} {D : SymmMonoidalObject C}

open InfinityCat in
/-- In a model an evaluation at `b` sends the symmetric monoidal functor of a natural
transformation `θ` to an object joined to the image of `θ b`. -/
theorem exists_vertex_evaluation_natTrans (hLm : IsModel L)
    {B B' : SegalGamma ⥤ InftyNCat.{u} n} (θ : B ⟶ B') (hD : D.diagram = imageDiagram L B')
    (b : (B.obj (1 : ℕ)).obj.Obj) :
    ∃ g : Δ[0] ⟶ funSpace L hLm B D, ∀ φ, IsEvaluation L hLm B D b φ →
      ∀ g' : Δ[0] ⟶ objectSpace L D,
        (SSet.mapSpace.edge g').edge =
            ((nerve.edgeMk (pick (((θ.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) b))).map
              L).edge →
          ∃ h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ objectSpace L D,
            SSet.ι₀ ≫ h = g' ∧ SSet.ι₁ ≫ h = g ≫ φ := by
  have := (isModel_iff.1 hLm).1
  let down : nerve (Strict.{u} n) ⟶ nerve (InftyNCat.{u} n) :=
    { app := fun _ => ↾fun s => s ⋙ AsSmall.down
      naturality := fun _ _ _ => rfl }
  let α : (AsSmall.down ⋙ B ⋙ AsSmall.up : AsSmall.{u + 1} SegalGamma ⥤ Strict.{u} n) ⟶
      AsSmall.down ⋙ B' ⋙ AsSmall.up :=
    Functor.whiskerLeft AsSmall.down (Functor.whiskerRight θ AsSmall.up)
  have h₀ : SSet.ι₀ ≫ InfinityCat.nerveHomotopy α ≫ down ≫ L = imageDiagram L B := by
    rw [← Category.assoc, InfinityCat.ι₀_nerveHomotopy, ← Category.assoc]
    exact congrArg (· ≫ L) rfl
  have h₁ : SSet.ι₁ ≫ InfinityCat.nerveHomotopy α ≫ down ≫ L = D.diagram := by
    rw [hD, ← Category.assoc, InfinityCat.ι₁_nerveHomotopy, ← Category.assoc]
    exact congrArg (· ≫ L) rfl
  obtain ⟨g, hg⟩ := exists_vertex_of_homotopy _ (imageDiagram L B) D.diagram h₀ h₁
  refine ⟨g, fun φ hφ g' hg' => exists_homotopy_of_homMk_eq ?_⟩
  obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := exists_simplex_of_isEvaluation L hLm B D b hφ g
  have hU := underlying_eq_of_diagram_eq hD
  let e₀₁ := (nerve.edgeMk (pick b)).map L
  let e₁₂ : C.Edge (L.app (op ⦋0⦌) (nerveEquiv.symm (B.obj (1 : ℕ)))) D.underlying :=
    ((nerve.edgeMk (θ.app (1 : ℕ))).map L).ofEq rfl hU.symm
  have hcomp : (SSet.evalAt C (SegalGamma.vertex (1 : ℕ))).app _ (SSet.mapSpace.edge g).edge =
      e₁₂.edge := by
    refine (hg _).trans ?_
    rw [component_comp (InfinityCat.nerveHomotopy α) (down ≫ L)]
    refine congrArg (fun z => L.app (op ⦋1⦌) (down.app (op ⦋1⦌) z))
      (component_nerveHomotopy α (AsSmall.up.obj (1 : ℕ))) |>.trans ?_
    exact congrArg (L.app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  let c : SSet.Edge.CompStruct e₀₁ e₁₂ (SSet.mapSpace.edge (g ≫ φ)) :=
    SSet.Edge.CompStruct.mk σ hσ₂ (hσ₀.trans hcomp) hσ₁
  let c₀ : SSet.Edge.CompStruct e₀₁ ((nerve.edgeMk (θ.app (1 : ℕ))).map L)
      ((nerve.edgeMk (pick (((θ.app (1 : ℕ)).hom.app (op (zeroIndex n))).app (op ⦋0⦌) b))).map L) :=
    ((nerve.nonempty_compStruct_iff (pick b) (θ.app (1 : ℕ)) _).2 (pick_comp b _)).some.map L
  let c' : SSet.Edge.CompStruct e₀₁ e₁₂ (SSet.mapSpace.edge g') :=
    SSet.Edge.CompStruct.mk c₀.simplex c₀.d₂ c₀.d₀ (c₀.d₁.trans hg'.symm)
  exact (SSet.Truncated.HomotopyCategory.homMk_comp_homMk c'.toTruncated).symm.trans
    (SSet.Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated)

open InfinityCat in
/-- In every model an evaluation at `1` separates the
identity of the natural numbers from the zero homomorphism up to homotopy. -/
theorem exists_evaluation_not_homotopic {C : SSet.{1}}
    {L : nerve (InftyNCat.{0} n) ⟶ C} {D : SymmMonoidalObject C} (hLm : IsModel L)
    (hD : D.diagram = imageDiagram L (monoidObject n ℕ)) :
    ∃ (φ : funSpace L hLm (monoidObject n ℕ) D ⟶ objectSpace L D)
      (g g' : Δ[0] ⟶ funSpace L hLm (monoidObject n ℕ) D),
      IsEvaluation L hLm (monoidObject n ℕ) D (fun _ => 1) φ ∧
        ¬ ∃ h : (Δ[0] : SSet.{1}) ⊗ Δ[1] ⟶ objectSpace L D,
          SSet.ι₀ ≫ h = g ≫ φ ∧ SSet.ι₁ ≫ h = g' ≫ φ := by
  obtain ⟨hC, hL⟩ := isModel_iff.1 hLm
  obtain ⟨F, ⟨ψ⟩⟩ := InfinityCat.exists_extension_of_isLocalizationAt hL
    (levelwiseWeakEquivalences.{0} n).Q
    (fun _ _ _ hf => Localization.inverts _ (levelwiseWeakEquivalences.{0} n) _ hf)
  obtain ⟨φ, hφ⟩ := exists_isEvaluation L hLm (monoidObject n ℕ) D (fun _ => 1)
  obtain ⟨g, hg⟩ := exists_vertex_evaluation_natTrans hLm (monoidHom n (AddMonoidHom.id ℕ)) hD
    (fun _ => 1)
  obtain ⟨g', hg'⟩ := exists_vertex_evaluation_natTrans hLm (monoidHom n (0 : ℕ →+ ℕ)) hD
      (fun _ => 1)
  refine ⟨φ, g, g', hφ, fun ⟨h, h₀, h₁⟩ => ?_⟩
  have hU := underlying_eq_of_diagram_eq hD
  obtain ⟨g₁, hg₁⟩ := exists_vertex_pick hU (fun _ => (1 : ℕ))
  obtain ⟨g₀, hg₀⟩ := exists_vertex_pick hU (fun _ => (0 : ℕ))
  obtain ⟨k, k₀, k₁⟩ := hg φ hφ g₁ hg₁
  obtain ⟨k', k₀', k₁'⟩ := hg' φ hφ g₀ hg₀
  have e := ((homEquiv_map_edge_eq_of_homotopy F k k₀ k₁).trans
    (homEquiv_map_edge_eq_of_homotopy F h h₀ h₁)).trans
      (homEquiv_map_edge_eq_of_homotopy F k' k₀' k₁').symm
  have key : ∀ (r : Δ[0] ⟶ objectSpace L D) (z : Fin 1 → ℕ),
      (SSet.mapSpace.edge r).edge =
        ((nerve.edgeMk (pick (A := (monoidObject n ℕ).obj (1 : ℕ)) z)).map L).edge →
      Arrow.mk (nerve.homEquiv ((SSet.mapSpace.edge r).map F)) =
        Arrow.mk ((functorOfMap (L ≫ F)).map (pick (A := (monoidObject n ℕ).obj (1 : ℕ)) z)) :=
    fun r z hr => arrowMk_homEquiv_eq_of_edge_eq _ _ (congrArg (F.app (op ⦋1⦌)) hr)
  have hF := Arrow.mk_injective _ _
    (((key g₁ _ hg₁).symm.trans (congrArg Arrow.mk e)).trans (key g₀ _ hg₀))
  have hQ : (levelwiseWeakEquivalences.{0} n).Q.map
      (pick (A := (monoidObject n ℕ).obj (1 : ℕ)) (fun _ => 1)) =
      (levelwiseWeakEquivalences.{0} n).Q.map (pick (fun _ => 0)) := by
    rw [← NatIso.naturality_1 ψ, ← NatIso.naturality_1 ψ, hF]
  have : IsIso ((NUpleSimplicialSpace.toComponents n).app ((monoidObject n ℕ).obj (1 : ℕ)).obj) :=
    NUpleSimplicialSpace.isIso_toComponents_app _ fun _ => isIso_toComponentsSSet_app_discrete _
  exact one_ne_zero (congrFun ((pick_bijective _).1
    (InftyNCat.injective_Q_map _ _ hQ)) 0)

open InfinityCat in
/-- Two objects of the image of a `Γ`-object with discrete value at `⟨1⟩` that have one image in
the homotopy category come from one element. -/
theorem pick_eq_of_homEquiv_map_eq
    {F : C ⟶ nerve (levelwiseWeakEquivalences.{u} n).Localization}
    (ψ : functorOfMap (L ≫ F) ≅ (levelwiseWeakEquivalences.{u} n).Q) {A : InftyNCat.{u} n}
    (hA : IsIso ((NUpleSimplicialSpace.toComponents n).app A.obj))
    {g g' : Δ[0] ⟶ objectSpace L D} {x y : A.obj.Obj}
    (hg : (SSet.mapSpace.edge g).edge = ((nerve.edgeMk (pick x)).map L).edge)
    (hg' : (SSet.mapSpace.edge g').edge = ((nerve.edgeMk (pick y)).map L).edge)
    (h : nerve.homEquiv ((SSet.mapSpace.edge g).map F) =
      nerve.homEquiv ((SSet.mapSpace.edge g').map F)) : pick x = pick y := by
  have key : ∀ (r : Δ[0] ⟶ objectSpace L D) (z : A.obj.Obj),
      (SSet.mapSpace.edge r).edge = ((nerve.edgeMk (pick z)).map L).edge →
      Arrow.mk (nerve.homEquiv ((SSet.mapSpace.edge r).map F)) =
        Arrow.mk ((functorOfMap (L ≫ F)).map (pick z)) :=
    fun r z hr => arrowMk_homEquiv_eq_of_edge_eq _ _ (congrArg (F.app (op ⦋1⦌)) hr)
  have hF := Arrow.mk_injective _ _
    (((key g x hg).symm.trans (congrArg Arrow.mk h)).trans (key g' y hg'))
  refine @InftyNCat.injective_Q_map _ _ _ hA _ _ ?_
  dsimp only
  rw [← NatIso.naturality_1 ψ, ← NatIso.naturality_1 ψ, hF]

/-- The homotopy category sends an edge with the ends changed to the same morphism as an edge
joined to it. -/
theorem homEquiv_map_ofEq_eq {A : InftyNCat.{u} n}
    (F : C ⟶ nerve (levelwiseWeakEquivalences.{u} n).Localization)
    (hU : D.underlying = L.app (op ⦋0⦌) (nerveEquiv.symm A))
    {r r' : Δ[0] ⟶ objectSpace L D} (q : point n ⟶ A)
    (hr : (SSet.mapSpace.edge r).edge = ((nerve.edgeMk q).map L).edge)
    (h : nerve.homEquiv ((SSet.mapSpace.edge r).map F) =
      nerve.homEquiv ((SSet.mapSpace.edge r').map F)) :
    nerve.homEquiv (((SSet.mapSpace.edge r').ofEq rfl hU).map F) =
      nerve.homEquiv (((nerve.edgeMk q).map L).map F) :=
  Arrow.mk_injective _ _ (((InfinityCat.arrowMk_homEquiv_eq_of_edge_eq
    (((SSet.mapSpace.edge r').ofEq rfl hU).map F) ((SSet.mapSpace.edge r').map F) rfl).trans
    (congrArg Arrow.mk h).symm).trans
      (InfinityCat.arrowMk_homEquiv_eq_of_edge_eq _ (((nerve.edgeMk q).map L).map F)
        (congrArg (F.app (op ⦋1⦌)) hr)))

/-- The symmetric monoidal functors between two monoids are, up to homotopy of their values, the
homomorphisms: in every model the values of every vertex of their space at the objects are those
of exactly one additive map. -/
theorem existsUnique_monoidHom_of_vertex {M N : Type u} [AddCommMonoid M] [AddCommMonoid N]
    (hLm : IsModel L) (hD : D.diagram = imageDiagram L (monoidObject n N))
    (g : Δ[0] ⟶ funSpace L hLm (monoidObject n M) D) :
    ∃! f : M →+ N, ∀ (b : Fin 1 → M) (φ : funSpace L hLm (monoidObject n M) D ⟶ objectSpace L D),
      IsEvaluation L hLm (monoidObject n M) D b φ → ∀ g' : Δ[0] ⟶ objectSpace L D,
        (SSet.mapSpace.edge g').edge =
            ((nerve.edgeMk (pick (A := (monoidObject n N).obj (1 : ℕ)) (f ∘ b))).map L).edge →
          ∃ h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ objectSpace L D,
            SSet.ι₀ ≫ h = g' ∧ SSet.ι₁ ≫ h = g ≫ φ := by
  obtain ⟨hC, hL⟩ := isModel_iff.1 hLm
  obtain ⟨F, ⟨ψ⟩⟩ := InfinityCat.exists_extension_of_isLocalizationAt hL
    (levelwiseWeakEquivalences.{u} n).Q
    (fun _ _ _ hf => Localization.inverts _ (levelwiseWeakEquivalences.{u} n) _ hf)
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_vertex g
  obtain ⟨θ, hθ⟩ := exists_natTrans_of_transformation ψ H h₀ (h₁.trans hD)
  have hdisc : ∀ m, IsIso ((NUpleSimplicialSpace.toComponents n).app
      ((monoidObject n N).obj m).obj) := fun _ =>
    NUpleSimplicialSpace.isIso_toComponents_app _ fun _ => isIso_toComponentsSSet_app_discrete _
  choose η hη using fun m : SegalGamma =>
    @InftyNCat.surjective_Q_map _ ((monoidObject n M).obj m) ((monoidObject n N).obj m) (hdisc m)
      (θ.app m)
  let η' : monoidObject n M ⟶ monoidObject n N :=
    { app := η
      naturality := fun m m' f => @InftyNCat.injective_Q_map _ _ _ (hdisc m') _ _ (by
        simp only [CategoryTheory.Functor.map_comp]
        simp only [hη]
        exact θ.naturality f) }
  obtain ⟨f, hf, -⟩ := existsUnique_monoidHom_of_natTrans n η'
  have hU := underlying_eq_of_diagram_eq hD
  have key : ∀ (b : Fin 1 → M) (φ : funSpace L hLm (monoidObject n M) D ⟶ objectSpace L D),
      IsEvaluation L hLm (monoidObject n M) D b φ → ∀ g' : Δ[0] ⟶ objectSpace L D,
        (SSet.mapSpace.edge g').edge =
            ((nerve.edgeMk (pick (A := (monoidObject n N).obj (1 : ℕ)) (f ∘ b))).map L).edge →
          ∃ h : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ objectSpace L D,
            SSet.ι₀ ≫ h = g' ∧ SSet.ι₁ ≫ h = g ≫ φ := by
    intro b φ hφ g' hg'
    obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := exists_simplex_of_isEvaluation L hLm
      (monoidObject n M) D b hφ g
    obtain ⟨y, g'', hg'', k, k₀, k₁⟩ := exists_homotopy_pick hL hU (g ≫ φ)
    have hy : pick y = pick (A := (monoidObject n N).obj (1 : ℕ)) (f ∘ b) := by
      refine Eq.trans ?_ (pick_comp b ((monoidHom n f).app (1 : ℕ)))
      refine @InftyNCat.injective_Q_map _ _ _ (hdisc (1 : ℕ)) _ _ ?_
      rw [← hf]
      simp only [CategoryTheory.Functor.map_comp]
      exact ((congrArg (_ ≫ ·) (hη (1 : ℕ))).trans (hθ _ (pick b) (pick y) σ
        ((SSet.mapSpace.edge (g ≫ φ)).ofEq rfl hU) hσ₂ (hσ₀.trans (hH _)) hσ₁
        (homEquiv_map_ofEq_eq F hU (pick y) hg''
          (homEquiv_map_edge_eq_of_homotopy F k k₀ k₁)))).symm
    have hy' : g' = g'' := SSet.mapSpace.edge_bijective.1 (SSet.Edge.ext (hg'.trans
      ((congrArg (fun p => ((nerve.edgeMk p).map L).edge) hy).symm.trans hg''.symm)))
    exact ⟨k, k₀.trans hy'.symm, k₁⟩
  refine ⟨f, key, fun f' hf' => AddMonoidHom.ext fun a => ?_⟩
  let b : Fin 1 → M := fun _ => a
  obtain ⟨φ, hφ⟩ := exists_isEvaluation L hLm (monoidObject n M) D b
  obtain ⟨g₁, hg₁⟩ := exists_vertex_pick hU (f ∘ b)
  obtain ⟨g₂, hg₂⟩ := exists_vertex_pick hU (f' ∘ b)
  obtain ⟨k₁, k₁₀, k₁₁⟩ := key b φ hφ g₁ hg₁
  obtain ⟨k₂, k₂₀, k₂₁⟩ := hf' b φ hφ g₂ hg₂
  have e := pick_eq_of_homEquiv_map_eq ψ (hdisc (1 : ℕ)) hg₂ hg₁
    ((homEquiv_map_edge_eq_of_homotopy F k₂ k₂₀ k₂₁).trans
      (homEquiv_map_edge_eq_of_homotopy F k₁ k₁₀ k₁₁).symm)
  exact congrFun ((pick_bijective _).1 e) 0

/-- There is a model in which an evaluation at `1` separates two symmetric monoidal functors
from the natural numbers to themselves up to homotopy, so that these are not homotopic. -/
theorem exists_model_evaluation_not_homotopic :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hLm : IsModel L)
      (D : SymmMonoidalObject C)
      (φ : funSpace L hLm (monoidObject n ℕ) D ⟶ objectSpace L D)
      (g g' : Δ[0] ⟶ funSpace L hLm (monoidObject n ℕ) D),
      D.diagram = imageDiagram L (monoidObject n ℕ) ∧
        IsEvaluation L hLm (monoidObject n ℕ) D (fun _ => 1) φ ∧
        (¬ ∃ h : (Δ[0] : SSet.{1}) ⊗ Δ[1] ⟶ funSpace L hLm (monoidObject n ℕ) D,
          SSet.ι₀ ≫ h = g ∧ SSet.ι₁ ≫ h = g') ∧
        ¬ ∃ h : (Δ[0] : SSet.{1}) ⊗ Δ[1] ⟶ objectSpace L D,
          SSet.ι₀ ≫ h = g ≫ φ ∧ SSet.ι₁ ≫ h = g' ≫ φ := by
  obtain ⟨C, L, hLm⟩ := exists_isModel.{0} n
  obtain ⟨D, hD⟩ := exists_symmMonoidalObject hLm (monoidObject n ℕ)
    (GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n ℕ)
  obtain ⟨φ, g, g', hφ, hne⟩ := exists_evaluation_not_homotopic hLm hD
  exact ⟨C, L, hLm, D, φ, g, g', hD, hφ, fun ⟨h, h₀, h₁⟩ => hne ⟨h ≫ φ,
    by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁]⟩, hne⟩

/-- A constant map is no evaluation: some map from a space of symmetric monoidal functors to the
space of objects is none. -/
theorem exists_not_isEvaluation :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hLm : IsModel L)
      (D : SymmMonoidalObject C) (φ : funSpace L hLm (monoidObject n ℕ) D ⟶ objectSpace L D),
      ¬ IsEvaluation L hLm (monoidObject n ℕ) D (fun _ => 1) φ := by
  obtain ⟨C, L, hLm, D, φ, g, g', -, hφ, -, hne⟩ := exists_model_evaluation_not_homotopic (n := n)
  refine ⟨C, L, hLm, D, SSet.stdSimplex.isTerminalObj₀.from _ ≫ g ≫ φ, fun hc => hne ?_⟩
  obtain ⟨h, h₀, h₁⟩ := exists_homotopy_of_isEvaluation L hLm (monoidObject n ℕ) D _ hc hφ
  refine ⟨(g' ▷ Δ[1]) ≫ h, ?_, ?_⟩
  · rw [SSet.ι₀_comp_assoc, h₀, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (g' ≫ _) (𝟙 _), Category.id_comp]
  · rw [SSet.ι₁_comp_assoc, h₁]

end EvaluationModels

/-! ### Objects that are no images -/

section Thickened

variable (n : ℕ)

/-- In some model a symmetric monoidal object whose underlying object is no image receives a
symmetric monoidal functor from a complete one that has a fully dualizable object. -/
theorem exists_model_vertex_of_ne_image :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (_ : IsModel L)
      (B : SegalGamma ⥤ InftyNCat.{0} n) (D : SymmMonoidalObject C)
      (b : (B.obj (1 : ℕ)).obj.Obj)
      (_ : Δ[0] ⟶ SSet.mapSpace (SSet.Fun SegalGamma.liftedNerve.{1} C)
        (SSet.diagramVertex (imageDiagram L B)) (SSet.diagramVertex D.diagram)),
      (∀ A : InftyNCat.{0} n, D.underlying ≠ L.app (op ⦋0⦌) (nerveEquiv.symm A)) ∧
        IsSymmetricMonoidalComplete (B ⋙ ObjectProperty.ι _) ∧
        IsFullyDualizable (B ⋙ ObjectProperty.ι _) b := by
  obtain ⟨C, L, hLm⟩ := exists_isModel.{0} n
  obtain ⟨hC, hL⟩ := isModel_iff.1 hLm
  let p : Bool → (nerve (Codiscrete (ULift.{1} Bool))) _⦋0⦌ := fun a =>
    nerveEquiv.symm (Codiscrete.mk ⟨a⟩)
  let i : Bool → (C ⟶ C ⊗ nerve (Codiscrete (ULift.{1} Bool))) := fun a =>
    lift (𝟙 C) (SSet.const (p a))
  have hi : ∀ a, IsModel (L ≫ i a) := fun a => isModel_iff.2
    ⟨SSet.quasicategory_prod_nerve_codiscrete C,
      InfinityCat.isLocalizationAt_comp_of_isEquivalence hL
        (isEquivalence_lift_id_const (p a))⟩
  have hB := GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma n PUnit.{1}
  obtain ⟨D, hD⟩ := exists_symmMonoidalObject (hi true) (monoidObject n PUnit.{1}) hB
  let c : (SegalGamma.liftedNerve.{1} ⊗ Δ[1] : SSet.{1}) _⦋0⦌ → ULift.{1} Bool :=
    fun q => if SSet.stdSimplex.obj₀Equiv q.2 = 0 then ⟨false⟩ else ⟨true⟩
  let H : SegalGamma.liftedNerve.{1} ⊗ Δ[1] ⟶ C ⊗ nerve (Codiscrete (ULift.{1} Bool)) :=
    lift (fst _ _ ≫ imageDiagram L (monoidObject n PUnit.{1}))
      (toCodiscrete c)
  have hend : ∀ (e : SegalGamma.liftedNerve.{1} ⟶ SegalGamma.liftedNerve.{1} ⊗ Δ[1]) (j : Fin 2)
      (a : Bool), e ≫ fst _ _ = 𝟙 _ →
      e ≫ snd _ _ = SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) →
      (if j = 0 then (⟨false⟩ : ULift.{1} Bool) else ⟨true⟩) = ⟨a⟩ →
      e ≫ H = imageDiagram (L ≫ i a) (monoidObject n PUnit.{1}) := by
    intro e j a h₁ h₂ ha
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [H, i, imageDiagram, reassoc_of% h₁]
    · rw [Category.assoc, lift_snd, imageDiagram, Category.assoc, Category.assoc, lift_snd,
        SSet.comp_const, SSet.comp_const]
      refine SSet.hom_ext_nerve_codiscrete fun z => ?_
      refine Codiscrete.equivFun.injective (funext fun k => ?_)
      obtain rfl : k = 0 := Fin.fin_one_eq_zero k
      refine Eq.trans (b := c (e.app (op ⦋0⦌) z))
        (congrArg Codiscrete.as (toCodiscrete_app_vertex c (e.app (op ⦋0⦌) z))) ?_
      refine Eq.trans ?_ (congrArg (fun q : (nerve (Codiscrete (ULift.{1} Bool))) _⦋0⦌ =>
        (q.obj 0).as) (InfinityCat.const_app_vertex (p a) _).symm)
      refine Eq.trans ?_ ha
      exact congrArg (fun l => if l = (0 : Fin 2) then (⟨false⟩ : ULift.{1} Bool) else ⟨true⟩)
        (((congrArg SSet.stdSimplex.obj₀Equiv ((congrArg (fun f => f.app (op ⦋0⦌) z) h₂).trans
          (InfinityCat.const_app_vertex _ z)))).trans (Equiv.apply_symm_apply _ j))
  obtain ⟨g, -⟩ := exists_vertex_of_homotopy H (imageDiagram (L ≫ i false) _) D.diagram
    (hend _ 0 false (SSet.ι₀_fst _) (SSet.ι₀_snd _) rfl)
    ((hend _ 1 true (SSet.ι₁_fst _) (SSet.ι₁_snd _) rfl).trans hD.symm)
  refine ⟨_, L ≫ i false, hi false, monoidObject n PUnit.{1}, D,
    (fun _ => PUnit.unit : Fin 1 → PUnit.{1}), g, fun A h => ?_, hB,
    ⟨_, 𝟙 _, _, isSymmetricMonoidal_monoidGamma n PUnit.{1},
      (hasDuals_monoidGamma_iff PUnit.{1} n).2 fun _ => isAddUnit_of_subsingleton _,
      IsEquivalentObj.refl _ _⟩⟩
  have h' := (underlying_eq_of_diagram_eq hD).symm.trans h
  have h'' := congrArg (fun q : (nerve (Codiscrete (ULift.{1} Bool))) _⦋0⦌ => (q.obj 0).as.down)
    (((InfinityCat.const_app_vertex (p true) _).symm.trans (congrArg Prod.snd h')).trans
      (InfinityCat.const_app_vertex (p false) _))
  exact Bool.false_ne_true h''.symm

/-- An object that is no image can receive a symmetric monoidal functor, and then has an
evaluation. -/
theorem exists_model_evaluation_of_ne_image :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hLm : IsModel L)
      (B : SegalGamma ⥤ InftyNCat.{0} n) (D : SymmMonoidalObject C)
      (b : (B.obj (1 : ℕ)).obj.Obj) (φ : funSpace L hLm B D ⟶ objectSpace L D),
      (∀ A : InftyNCat.{0} n, D.underlying ≠ L.app (op ⦋0⦌) (nerveEquiv.symm A)) ∧
        Nonempty (Δ[0] ⟶ funSpace L hLm B D) ∧ IsEvaluation L hLm B D b φ := by
  obtain ⟨C, L, hLm, B, D, b, g, hne, -, -⟩ := exists_model_vertex_of_ne_image n
  obtain ⟨φ, hφ⟩ := exists_isEvaluation L hLm B D b
  exact ⟨C, L, hLm, B, D, b, φ, hne, ⟨g⟩, hφ⟩

/-- The transformations of the definition need not come from presentations of `D`: an object
that is no image can have a fully dualizable object. -/
theorem exists_model_mem_of_ne_image :
    ∃ (C : SSet.{1}) (L : nerve (InftyNCat.{0} n) ⟶ C) (hLm : IsModel L)
      (D : SymmMonoidalObject C),
      (∀ A : InftyNCat.{0} n, D.underlying ≠ L.app (op ⦋0⦌) (nerveEquiv.symm A)) ∧
        ∃ v : (objectSpace L D) _⦋0⦌, v ∈ (fullyDualizableSpace L hLm D).obj (op ⦋0⦌) := by
  obtain ⟨C, L, hLm, B, D, b, g, hne, hB, hb⟩ := exists_model_vertex_of_ne_image n
  obtain ⟨φ, hφ⟩ := exists_isEvaluation L hLm B D b
  obtain ⟨σ, h₂, h₀, h₁⟩ := exists_simplex_of_isEvaluation L hLm B D b hφ g
  obtain ⟨H, e₀, e₁, hH⟩ := exists_homotopy_of_vertex g
  refine ⟨C, L, hLm, D, hne, SSet.yonedaEquiv (g ≫ φ),
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).2
      ⟨B, H, b, σ, hB, e₀, e₁, hb, h₂, h₀.trans (hH _), h₁.trans ?_⟩⟩
  exact congrArg (fun k => (SSet.mapSpace.edge k).edge)
    (Equiv.symm_apply_apply SSet.yonedaEquiv (g ≫ φ)).symm

end Thickened

end ModelObjectSanity

end HigherCat
