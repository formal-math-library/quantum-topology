import Canon.Lemmas.DerivedGeometry.FamilyFunctorEdges
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.NerveClassClosure
import Canon.Lemmas.InfinityCat.RelativeLocalization.FamilySegal
import Canon.Lemmas.InfinityCat.RelativeLocalization.PowerRecognition

/-!
# The functors of a family on tuples are localisations if they are on tuples of length one

Let `pr : T ⥤ Cᵒᵖ × Fin_*` have strongly coCartesian lifts.  The simplices over an object `c` are
the nerve of the category of objects over `c`, which lies over pointed finite sets with strongly
coCartesian lifts.  If its fibres are powers of a category `A` and a class of fibrewise maps is
componentwise, the functor of a family on `c` is a localisation at it as soon as it localises `A`
on tuples of length one.

## Main definitions and results

* `DerivedGeometry.FamilyFibre pr c`, `DerivedGeometry.familyFibreIndex pr c`: the objects over
  `c`, over pointed finite sets;
* `DerivedGeometry.nerveFamilyFibreIso`: their nerve is `operatorFibre pr c`;
* `DerivedGeometry.verticalPart`: the maps of a class over identities;
* `DerivedGeometry.IsFamilyOver.isLocalization_of_powers`: the criterion;
* `DerivedGeometry.IsFamilyOver.isLocalization_of_fibre_powers`: the same with the powers given
  in the fibres of `pr`, read on tuples of length one.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

open Prestack Operators InfinityCat.RelativeLocalization

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]

/-- The objects over `c`, with the maps over its identity. -/
abbrev FamilyFibre (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (c : C) : Type (u + 1) :=
  (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}).Fiber (op c)

/-- The pointed finite sets of the objects over `c`. -/
abbrev familyFibreIndex (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (c : C) :
    FamilyFibre pr c ⥤ FinPtd.{u + 1} :=
  Functor.Fiber.fiberInclusion ⋙ pr ⋙ CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}

/-- The maps of a class that lie over identities. -/
def verticalPart (pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}) (W : MorphismProperty T) : MorphismProperty T :=
  fun A _ f => pr.IsHomLift (𝟙 (pr.obj A)) f ∧ W f

variable {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {c : C}

/-- A strongly coCartesian map is one over every map that it lifts. -/
theorem isStronglyCocartesian_of_isHomLift_of_self {I : Type*} [Category I] {p : T ⥤ I} {i j : I}
    {g : i ⟶ j} {a b : T} {φ : a ⟶ b} (hφ : p.IsStronglyCocartesian (p.map φ) φ)
    (h : p.IsHomLift g φ) : p.IsStronglyCocartesian g φ := by
  subst_hom_lift p g φ
  exact hφ

/-- A map over `c` lies over the identity of `c`. -/
theorem fst_map_fibre {a b : FamilyFibre pr c} (f : a ⟶ b) :
    (pr.map f.1).1 = eqToHom (a.2.trans b.2.symm) := by
  have := f.2
  refine (IsHomLift.fac' (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}) (𝟙 (op c)) f.1).trans ?_
  simp

/-- A map of objects over `c` whose first component is trivial lies over the identity of `c`. -/
theorem isHomLift_fst_of_eq {a b : T} (φ : a ⟶ b) (ha : (pr.obj a).1 = op c)
    (hb : (pr.obj b).1 = op c) (h : (pr.map φ).1 = eqToHom (ha.trans hb.symm)) :
    (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}).IsHomLift (𝟙 (op c)) φ := by
  refine IsHomLift.of_fac' _ _ _ ha hb (h.trans ?_)
  simp

/-- A map over `c` that is strongly coCartesian is one of the objects over `c`. -/
theorem isStronglyCocartesian_familyFibre {a b : FamilyFibre pr c} (φ : a ⟶ b)
    (hφ : pr.IsStronglyCocartesian (pr.map φ.1) φ.1) :
    (familyFibreIndex pr c).IsStronglyCocartesian ((familyFibreIndex pr c).map φ) φ := by
  refine IsUniversalArrow.isStronglyCocartesian (fun d g w hw => ?_) (IsHomLift.map _ φ)
  let h : pr.obj b.1 ⟶ pr.obj d.1 := Prod.mkHom (eqToHom (b.2.trans d.2.symm)) w
  have hg : pr.map φ.1 ≫ h = pr.map g.1 := Prod.ext
    ((congrArg (· ≫ eqToHom (b.2.trans d.2.symm)) (fst_map_fibre φ)).trans
      ((eqToHom_trans (a.2.trans b.2.symm) (b.2.trans d.2.symm)).trans (fst_map_fibre g).symm))
    hw
  have : pr.IsHomLift (pr.map φ.1 ≫ h) g.1 := hg ▸ IsHomLift.map pr g.1
  obtain ⟨χ, ⟨hχ, hfac⟩, huniq⟩ :=
    Functor.IsStronglyCocartesian.universal_property pr (pr.map φ.1) φ.1 h _ rfl g.1
  have hmap : pr.map χ = h := (IsHomLift.eq_of_isHomLift pr h χ).symm
  refine ⟨⟨χ, isHomLift_fst_of_eq χ b.2 d.2 (congrArg Prod.fst hmap)⟩,
    ⟨congrArg Prod.snd hmap, Subtype.ext hfac⟩, fun χ' hχ' => Subtype.ext (huniq χ'.1 ⟨?_, ?_⟩)⟩
  · have hh : pr.map χ'.1 = h := Prod.ext (fst_map_fibre χ') hχ'.1
    rw [← hh]
    exact IsHomLift.map pr χ'.1
  · exact congrArg Subtype.val hχ'.2

variable (hp : ∀ (a : T) {i : Cᵒᵖ × FinPtd.{u + 1}} (g : pr.obj a ⟶ i),
  ∃ (b : T) (ψ : a ⟶ b), pr.IsStronglyCocartesian g ψ)

include hp in
/-- Over every pointed map there is a strongly coCartesian map of objects over `c`, strongly
coCartesian in the whole category. -/
theorem exists_lift_familyFibre (a : FamilyFibre pr c) {d : FinPtd.{u + 1}}
    (φ : (familyFibreIndex pr c).obj a ⟶ d) :
    ∃ (b : FamilyFibre pr c) (ψ : a ⟶ b), (familyFibreIndex pr c).IsStronglyCocartesian φ ψ ∧
      pr.IsStronglyCocartesian (pr.map ψ.1) ψ.1 := by
  let g : pr.obj a.1 ⟶ ((op c, d) : Cᵒᵖ × FinPtd.{u + 1}) := Prod.mkHom (eqToHom a.2) φ
  obtain ⟨b, ψ, hψ⟩ := hp a.1 g
  have := hψ.toIsHomLift
  have hb : pr.obj b = (op c, d) := IsHomLift.codomain_eq pr g ψ
  have hf := IsHomLift.fac' pr g ψ
  let ψ' : a ⟶ (⟨b, congrArg Prod.fst hb⟩ : FamilyFibre pr c) :=
    ⟨ψ, isHomLift_fst_of_eq ψ a.2 (congrArg Prod.fst hb) (by
      rw [hf]
      simp [g, eqToHom_fst])⟩
  have hψ' : pr.IsStronglyCocartesian (pr.map ψ'.1) ψ'.1 := isStronglyCocartesian_map_self hψ
  refine ⟨_, ψ', ?_, hψ'⟩
  refine (isUniversalArrow_of_isStronglyCocartesian
    (isStronglyCocartesian_familyFibre ψ' hψ')).isStronglyCocartesian ?_
  refine IsHomLift.of_fac' _ _ _ rfl (congrArg Prod.snd hb) ?_
  show (pr.map ψ).2 = _
  rw [hf]
  simp [g, eqToHom_snd]
  rfl

include hp in
/-- A strongly coCartesian map of objects over `c` is strongly coCartesian. -/
theorem isStronglyCocartesian_of_familyFibre {a b : FamilyFibre pr c} {i j : FinPtd.{u + 1}}
    {φ : i ⟶ j} {f : a ⟶ b} (hf : (familyFibreIndex pr c).IsStronglyCocartesian φ f) :
    pr.IsStronglyCocartesian (pr.map f.1) f.1 := by
  have hf' := (isUniversalArrow_of_isStronglyCocartesian hf).isStronglyCocartesian
    (IsHomLift.map (familyFibreIndex pr c) f)
  obtain ⟨b', ψ, hψ, hψ'⟩ := exists_lift_familyFibre hp a ((familyFibreIndex pr c).map f)
  let χ := Functor.IsCocartesian.codomainUniqueUpToIso (familyFibreIndex pr c)
    ((familyFibreIndex pr c).map f) ψ f
  have hfac : ψ ≫ χ.hom = f :=
    Functor.IsCocartesian.fac (familyFibreIndex pr c) ((familyFibreIndex pr c).map f) ψ f
  have e : f.1 = ψ.1 ≫ χ.hom.1 := (congrArg Subtype.val hfac).symm
  have : IsIso χ.hom.1 := Functor.Fiber.fiberInclusion.map_isIso χ.hom
  rw [e, Functor.map_comp]
  have : pr.IsHomLift (pr.map χ.hom.1) χ.hom.1 := IsHomLift.map _ _
  infer_instance

/-- A map over `c` whose pointed map is the identity lies over the identity. -/
theorem isHomLift_id_of_familyFibre {a b : FamilyFibre pr c} (f : a ⟶ b)
    [hf : (familyFibreIndex pr c).IsHomLift (𝟙 ((familyFibreIndex pr c).obj a)) f] :
    pr.IsHomLift (𝟙 (pr.obj a.1)) f.1 := by
  have hb : pr.obj b.1 = pr.obj a.1 := Prod.ext (b.2.trans a.2.symm)
    (@IsHomLift.codomain_eq _ _ _ _ (familyFibreIndex pr c) _ _ _ _
      (𝟙 ((familyFibreIndex pr c).obj a)) f hf)
  refine IsHomLift.of_fac' _ _ _ rfl hb (Prod.ext ?_ ?_)
  · rw [fst_map_fibre]
    simp [eqToHom_fst]
  · refine (IsHomLift.fac' (familyFibreIndex pr c)
      (𝟙 ((familyFibreIndex pr c).obj a)) f).trans ?_
    simp [eqToHom_snd]
    rfl

include hp in
/-- A stable class of vertical maps is one on the objects over `c`. -/
theorem isStableVertical_familyFibre {V : MorphismProperty T} (hV : IsStableVertical pr V) :
    IsStableVertical (familyFibreIndex pr c) (V.inverseImage Functor.Fiber.fiberInclusion) where
  vertical a b f hf := by
    have := hV.vertical f.1 hf
    have hb : pr.obj b.1 = pr.obj a.1 := IsHomLift.codomain_eq pr (𝟙 (pr.obj a.1)) f.1
    refine IsHomLift.of_fac' _ _ _ rfl (congrArg Prod.snd hb) ?_
    refine (congrArg Prod.snd (IsHomLift.fac' pr (𝟙 (pr.obj a.1)) f.1)).trans ?_
    simp [eqToHom_snd]
    rfl
  iso a b f _ _ :=
    have : IsIso f.1 := Functor.Fiber.fiberInclusion.map_isIso f
    hV.iso f.1 (isHomLift_id_of_familyFibre f)
  comp _ _ _ f g hf hg := hV.comp f.1 g.1 hf hg
  transport a a' b b' i j φ f f' w w' hf hf' hw' hsq hw := by
    have h₁ := isStronglyCocartesian_of_familyFibre hp hf
    have h₂ := isStronglyCocartesian_of_familyFibre hp hf'
    obtain rfl := IsHomLift.domain_eq (familyFibreIndex pr c) φ f
    obtain rfl := IsHomLift.codomain_eq (familyFibreIndex pr c) φ f
    have := isHomLift_id_of_familyFibre w'
    refine hV.transport (pr.map f.1) f.1 f'.1 w.1 w'.1 h₁ ?_ this (congrArg Subtype.val hsq) hw
    have hb : pr.obj b.1 = pr.obj a.1 :=
      have := hV.vertical w.1 hw
      IsHomLift.codomain_eq pr (𝟙 (pr.obj a.1)) w.1
    have hb' : pr.obj b'.1 = pr.obj a'.1 := IsHomLift.codomain_eq pr (𝟙 (pr.obj a'.1)) w'.1
    refine isStronglyCocartesian_of_isHomLift_of_self h₂ (IsHomLift.of_fac' _ _ _ hb hb' ?_)
    have := hV.vertical w.1 hw
    have e₁ := IsHomLift.fac' pr (𝟙 (pr.obj a.1)) w.1
    have e₂ := IsHomLift.fac' pr (𝟙 (pr.obj a'.1)) w'.1
    have e₃ := (pr.map_comp f.1 w'.1).symm.trans
      ((congrArg (fun t => pr.map t) (congrArg Subtype.val hsq)).trans (pr.map_comp w.1 f'.1))
    rw [e₁, e₂] at e₃
    simp only [Category.id_comp, eqToHom_trans] at e₃
    exact (eqToHom_comp_iff _ _ _).1 e₃.symm

section Nerve

variable (pr c)

/-- The nerve of the objects over `c` in the simplices over `c`. -/
theorem range_nerveMap_fiberInclusion_le :
    Subcomplex.range (nerveMap (Functor.Fiber.fiberInclusion : FamilyFibre pr c ⥤ T)) ≤
      operatorFibre pr c :=
  range_le_fibre _ _ _ <| by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (fun F : FamilyFibre pr c ⥤ Cᵒᵖ =>
      (show ComposableArrows (FamilyFibre pr c) d.unop.len from x) ⋙ F)
      Functor.Fiber.fiberInclusion_comp_eq_const

/-- A simplex over `c` is a chain of objects over `c`. -/
theorem comp_eq_const_of_mem {d : SimplexCategoryᵒᵖ} (x : (nerve T).obj d)
    (hx : x ∈ (operatorFibre pr c).obj d) :
    (show ComposableArrows T d.unop.len from x) ⋙ pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1} =
      (Functor.const _).obj (op c) := by
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hx
  exact hφ.symm.trans rfl

/-- **The simplices over `c` are the nerve of the objects over `c`.** -/
def nerveFamilyFibreIso : nerve (FamilyFibre pr c) ≅ (operatorFibre pr c : SSet.{u + 1}) where
  hom := Subcomplex.lift _ (range_nerveMap_fiberInclusion_le pr c)
  inv :=
    { app := fun d => ↾fun x =>
        (Functor.Fiber.inducedFunctor (comp_eq_const_of_mem pr c x.1 x.2) :
          ComposableArrows (FamilyFibre pr c) d.unop.len)
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The isomorphism is the inclusion of the objects over `c`. -/
theorem nerveFamilyFibreIso_hom_ι :
    (nerveFamilyFibreIso pr c).hom ≫ (operatorFibre pr c).ι =
      nerveMap (Functor.Fiber.fiberInclusion : FamilyFibre pr c ⥤ T) :=
  Subcomplex.lift_ι _ (range_nerveMap_fiberInclusion_le pr c)

end Nerve

variable {k : Type u} [CommRing k] [Algebra ℚ k] {G : C ⥤ Prestack k}
  {Φ : (familyPairs pr G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ c, (operatorFibre pr c : SSet.{u + 1}) ⟶ QCohTensor (G.obj c)}

include hp in
/-- The functor of a family on `c` is a symmetric monoidal map out of the objects over `c`. -/
theorem IsFamilyOver.isSymMonFunctor (h : IsFamilyOver pr G Φ Λ) :
    IsSymMonFunctor (operatorProj (familyFibreIndex pr c)) (qcohProj (G.obj c))
      ((nerveFamilyFibreIso pr c).hom ≫ Λ c) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [Category.assoc, h.proj, ← Category.assoc, nerveFamilyFibreIso_hom_ι]
    rfl
  · obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hφ := isStronglyCocartesian_of_familyFibre hp
      (RelativeLocalization.isStronglyCocartesian_of_isCoCartesianEdge φ he)
    exact h.isCoCartesianEdge_app c
      ((nerveFamilyFibreIso pr c).hom.app _ (ComposableArrows.mk₁ φ)) hφ

variable {A : Type (u + 1)} [Category.{u} A] {W₀ : MorphismProperty A}

include hp in
/-- **A family localises tuples if it localises tuples of length one.** -/
theorem IsFamilyOver.isLocalization_of_powers (h : IsFamilyOver pr G Φ Λ)
    (W : MorphismProperty T) [W.RespectsIso]
    (hWiso : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (pr.map f))
    (hW : IsStableVertical pr (verticalPart pr W))
    (Ψ : ∀ n : ℕ, (Fin n → A) ⥤ (familyFibreIndex pr c).Fiber (FinPtd.of.{u + 1} n))
    (hΨ : ∀ n, (Ψ n).IsEquivalence)
    (π : ∀ n (a : Fin n), Ψ n ⋙ Functor.Fiber.fiberInclusion ⟶
      (componentTuple n a ⋙ Ψ 1) ⋙ Functor.Fiber.fiberInclusion)
    (hπ : ∀ n a K, (familyFibreIndex pr c).IsStronglyCocartesian (FinPtd.rho.{u + 1} n a)
      ((π n a).app K))
    (hWΨ : ∀ n ⦃K L : Fin n → A⦄ (f : K ⟶ L),
      verticalPart pr W ((Ψ n).map f).1.1 ↔ ∀ a, W₀ (f a))
    {l : nerve A ⟶ (fibre (qcohProj (G.obj c)) (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre (qcohProj (G.obj c)) (NFin.pt 1)).ι =
      nerveMap ((Functor.pi' fun _ : Fin 1 => 𝟭 A) ⋙ Ψ 1 ⋙ Functor.Fiber.fiberInclusion) ≫
        (nerveFamilyFibreIso pr c).hom ≫ Λ c)
    (hl : IsLocalizationAt (nerveEdges W₀) l) :
    InfinityCat.IsLocalization (Λ c) {e | W (show ComposableArrows T 1 from e.1).hom} := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) (G.obj c)
  have : InnerFibration (qcohProj (G.obj c)) := hq.isCoCartesianFibration.1
  have : Quasicategory (QCohTensor (G.obj c) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (qcohProj (G.obj c))
  let ν := nerveFamilyFibreIso pr c
  have hloc := isLocalizationAt_of_powers (fun a d φ => by
      obtain ⟨b, ψ, hψ, -⟩ := exists_lift_familyFibre hp a φ
      exact ⟨b, ψ, hψ⟩) (isStableVertical_familyFibre hp hW) Ψ hΨ π hπ hWΨ hq
    (h.isSymMonFunctor hp) hlι hl
  -- all maps of the class are inverted with the vertical ones
  have hgen := isLocalizationAt_of_generated
    (T := nerveEdges (W.inverseImage (Functor.Fiber.fiberInclusion : FamilyFibre pr c ⥤ T)))
    hloc (fun _ he => he.2) fun E hE F hF e he => by
      obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
      have := hWiso f.1 he
      obtain ⟨b', χ, hχ, hχ'⟩ := exists_lift_familyFibre hp a ((familyFibreIndex pr c).map f)
      have : IsIso ((familyFibreIndex pr c).map f) :=
        (CategoryTheory.Prod.snd Cᵒᵖ FinPtd.{u + 1}).map_isIso (pr.map f.1)
      have : IsIso χ :=
        Functor.IsStronglyCocartesian.isIso_of_base_isIso (familyFibreIndex pr c)
          ((familyFibreIndex pr c).map f) χ
      let g : b' ⟶ b := inv χ ≫ f
      have hg : (W.inverseImage Functor.Fiber.fiberInclusion) g :=
        have : IsIso (inv χ).1 := Functor.Fiber.fiberInclusion.map_isIso (inv χ)
        MorphismProperty.RespectsIso.precomp W (inv χ).1 f.1 he
      have hgv : (familyFibreIndex pr c).IsHomLift (𝟙 ((familyFibreIndex pr c).obj b')) g := by
        have hb : (familyFibreIndex pr c).obj b' = (familyFibreIndex pr c).obj b :=
          IsHomLift.codomain_eq _ ((familyFibreIndex pr c).map f) χ
        refine IsHomLift.of_fac' _ _ _ rfl hb.symm ?_
        have e := IsHomLift.fac' (familyFibreIndex pr c) ((familyFibreIndex pr c).map f) χ
        simp only [g, Functor.map_comp, Functor.map_inv]
        rw [IsIso.inv_comp_eq, e]
        simp
      rw [show f = χ ≫ g from (IsIso.hom_inv_id_assoc χ f).symm]
      exact isInvertibleEdge_app_comp F
        (LocalizationExistence.isInvertibleEdge_app F (isInvertibleEdge_nerve_mk₁ χ))
        (hF _ ⟨isHomLift_id_of_familyFibre g, hg⟩)
  have : Quasicategory (operatorFibre pr c : SSet.{u + 1}) := quasicategory_of_iso ν
  refine isLocalization_of_isLocalizationAt_mem ?_
  have hiso := isLocalizationAt_iso_comp ν.symm
    (S := fun e : (operatorFibre pr c : SSet.{u + 1}) _⦋1⦌ =>
      W (show ComposableArrows T 1 from e.1).hom) (fun _ => Iff.rfl) hgen
  rwa [Iso.symm_hom, Iso.inv_hom_id_assoc] at hiso

variable (pr c) in
/-- The fibre of `pr` over `c` and a pointed set, in the objects over `c`. -/
def fibreToFamilyFibre (d : FinPtd.{u + 1}) :
    pr.Fiber ((op c, d) : Cᵒᵖ × FinPtd.{u + 1}) ⥤ (familyFibreIndex pr c).Fiber d where
  obj x := ⟨⟨x.1, congrArg Prod.fst x.2⟩, congrArg Prod.snd x.2⟩
  map {x y} f :=
    ⟨⟨f.1, isHomLift_fst_of_eq f.1 (congrArg Prod.fst x.2) (congrArg Prod.fst y.2) (by
        have := f.2
        rw [IsHomLift.fac' pr (𝟙 ((op c, d) : Cᵒᵖ × FinPtd.{u + 1})) f.1]
        simp [eqToHom_fst])⟩, by
      have := f.2
      refine IsHomLift.of_fac' _ _ _ (congrArg Prod.snd x.2) (congrArg Prod.snd y.2) ?_
      refine (congrArg Prod.snd
        (IsHomLift.fac' pr (𝟙 ((op c, d) : Cᵒᵖ × FinPtd.{u + 1})) f.1)).trans ?_
      simp [eqToHom_snd]
      exact (eqToHom_trans _ _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance (d : FinPtd.{u + 1}) : (fibreToFamilyFibre pr c d).IsEquivalence where
  faithful := ⟨fun h => Subtype.ext (congrArg (fun t => t.1.1) h)⟩
  full := ⟨fun {x y} g => by
    refine ⟨⟨g.1.1, IsHomLift.of_fac' _ _ _ x.2 y.2 (Prod.ext ?_ ?_)⟩, rfl⟩
    · refine (fst_map_fibre g.1).trans ?_
      simp [eqToHom_fst]
      rfl
    · have := g.2
      refine (IsHomLift.fac' (familyFibreIndex pr c) (𝟙 d) g.1).trans ?_
      simp [eqToHom_snd]
      rfl⟩
  essSurj := ⟨fun z => ⟨⟨z.1.1, Prod.ext z.1.2 z.2⟩, ⟨Iso.refl _⟩⟩⟩

include hp in
/-- **A family localises tuples if it localises tuples of length one**, with the powers given in
the fibres of `pr`. -/
theorem IsFamilyOver.isLocalization_of_fibre_powers (h : IsFamilyOver pr G Φ Λ)
    (W : MorphismProperty T) [W.RespectsIso]
    (hWiso : ∀ ⦃a b : T⦄ (f : a ⟶ b), W f → IsIso (pr.map f))
    (hW : IsStableVertical pr (verticalPart pr W))
    (Ψ : ∀ n : ℕ, (Fin n → A) ⥤ pr.Fiber ((op c, FinPtd.of n) : Cᵒᵖ × FinPtd.{u + 1}))
    (hΨ : ∀ n, (Ψ n).IsEquivalence)
    (π : ∀ n (a : Fin n), Ψ n ⋙ Functor.Fiber.fiberInclusion ⟶
      (componentTuple n a ⋙ Ψ 1) ⋙ Functor.Fiber.fiberInclusion)
    (hπ : ∀ n a K, pr.IsStronglyCocartesian
      (Prod.mkHom (𝟙 (op c)) (FinPtd.rho.{u + 1} n a)) ((π n a).app K))
    (hWΨ : ∀ n ⦃K L : Fin n → A⦄ (f : K ⟶ L),
      verticalPart pr W ((Ψ n).map f).1 ↔ ∀ a, W₀ (f a))
    {S : A ⥤ T}
    (hS : S = (Functor.pi' fun _ : Fin 1 => 𝟭 A) ⋙ Ψ 1 ⋙ Functor.Fiber.fiberInclusion)
    {s : nerve A ⟶ (operatorFibre pr c : SSet.{u + 1})}
    (hs : s ≫ (operatorFibre pr c).ι = nerveMap S)
    {l : nerve A ⟶ (fibre (qcohProj (G.obj c)) (NFin.pt 1) : SSet.{u + 1})}
    (hlι : l ≫ (fibre (qcohProj (G.obj c)) (NFin.pt 1)).ι = s ≫ Λ c)
    (hl : IsLocalizationAt (nerveEdges W₀) l) :
    InfinityCat.IsLocalization (Λ c) {e | W (show ComposableArrows T 1 from e.1).hom} := by
  let R := fun n : ℕ => fibreToFamilyFibre pr c (FinPtd.of.{u + 1} n)
  have := hΨ
  have hπ' : ∀ n (a : Fin n) (K : Fin n → A),
      (pr ⋙ CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1}).IsHomLift (𝟙 (op c)) ((π n a).app K) :=
    fun n a K => by
      have := (hπ n a K).toIsHomLift
      refine isHomLift_fst_of_eq _ (congrArg Prod.fst ((Ψ n).obj K).2)
        (congrArg Prod.fst ((Ψ 1).obj ((componentTuple n a).obj K)).2) ?_
      rw [IsHomLift.fac' pr (Prod.mkHom (𝟙 (op c)) (FinPtd.rho.{u + 1} n a)) ((π n a).app K)]
      simp [eqToHom_fst]
  refine h.isLocalization_of_powers hp W hWiso hW (fun n => Ψ n ⋙ R n)
    (fun n => Functor.isEquivalence_trans (Ψ n) (R n))
    (fun n a =>
      { app := fun K => ⟨(π n a).app K, hπ' n a K⟩
        naturality := fun K L f => Subtype.ext ((π n a).naturality f) })
    (fun n a K => ?_) hWΨ ?_ hl
  · refine isStronglyCocartesian_of_isHomLift_of_self (isStronglyCocartesian_familyFibre _
      (InfinityCat.RelativeLocalization.isStronglyCocartesian_map_self (hπ n a K))) ?_
    have := (hπ n a K).toIsHomLift
    refine IsHomLift.of_fac' _ _ _ (congrArg Prod.snd ((Ψ n).obj K).2)
      (congrArg Prod.snd ((Ψ 1).obj ((componentTuple n a).obj K)).2) ?_
    refine (congrArg Prod.snd (IsHomLift.fac' pr
      (Prod.mkHom (𝟙 (op c)) (FinPtd.rho.{u + 1} n a)) ((π n a).app K))).trans ?_
    simp [eqToHom_snd]
    rfl
  · rw [hlι]
    refine (congrArg (· ≫ Λ c) ?_).trans (Category.assoc _ _ _)
    apply (cancel_mono (operatorFibre pr c).ι).1
    rw [hs, hS, Category.assoc, nerveFamilyFibreIso_hom_ι]
    rfl

end DerivedGeometry
