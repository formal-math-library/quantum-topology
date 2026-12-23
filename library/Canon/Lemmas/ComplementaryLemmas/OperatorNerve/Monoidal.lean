import Canon.AlgebraicTopology.Quasicategory.Algebra.Rectification.Operators
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.InfinityOperad
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.ListTensor
import Canon.Lemmas.InfinityCat.TrivialOverAssociative

/-!
# The monoidal ∞-category of a monoidal category

The category of operators of a monoidal category lies over `Assoc`. Morphisms whose components are
isomorphisms are coCartesian, so the nerve of this category, and of its part on the objects of a
full subcategory that is closed under tensor products, is a monoidal ∞-category
(`Planar.isMonoidalInfinityCategory`).
-/

universe v w u

open CategoryTheory MonoidalCategory SSet

namespace ComplementaryLemmas.OperatorNerve

section Composite

variable {D : Type u} [Category.{v} D] {B B' : Type} [Category.{0} B] [Category.{0} B'] {P : D ⥤ B}
  {Q : B ⥤ B'} {x : D}

/-- A morphism that is coCartesian over `B`, with an image that is coCartesian over `B'`, is
coCartesian over `B'`. -/
theorem IsCocartesianOver.over_comp {y : D} {f : x ⟶ y} (hf : IsCocartesianOver P f)
    (hf' : IsCocartesianOver Q (P.map f)) : IsCocartesianOver (P ⋙ Q) f := by
  intro z g w hw
  obtain ⟨β, ⟨hβ, hβ'⟩, hu⟩ := hf' (P.map g) w hw
  obtain ⟨h, ⟨hh, hh'⟩, hu'⟩ := hf g β hβ'
  refine ⟨h, ⟨(congrArg Q.map hh).trans hβ, hh'⟩, fun k hk => hu' k ⟨hu _ ⟨hk.1, ?_⟩, hk.2⟩⟩
  rw [← P.map_comp, hk.2]

/-- A product relative to `B` whose image is a product relative to `B'` is a product relative to
`B'`. -/
theorem IsProductOver.over_comp {n : ℕ} {y : Fin n → D} {e : ∀ i, x ⟶ y i} (he : IsProductOver P e)
    (he' : IsProductOver Q fun i => P.map (e i)) : IsProductOver (P ⋙ Q) e := by
  intro z α g hg
  obtain ⟨β, ⟨hβ, hβ'⟩, hu⟩ := he' α (fun i => P.map (g i)) hg
  obtain ⟨f, ⟨hf, hf'⟩, hu'⟩ := he β g hβ'
  refine ⟨f, ⟨(congrArg Q.map hf).trans hβ, hf'⟩,
    fun k hk => hu' k ⟨hu _ ⟨hk.1, fun i => ?_⟩, hk.2⟩⟩
  rw [← P.map_comp, hk.2]

end Composite

section Assoc

/-- The object of `Assoc` with `n` elements. -/
abbrev assocOf (n : ℕ) : Assoc := n

/-- The map of `Assoc` that keeps one element. -/
def assocProj (n : ℕ) (i : Fin n) : assocOf n ⟶ assocOf 1 where
  toFinPointed := FinPointed.proj n i
  fibre _ := [i]
  nodup _ := List.nodup_singleton i
  mem_fibre k j := by
    by_cases h : k = i <;> simp [FinPointed.proj, FinPointed.ofPartial, h, Subsingleton.elim j 0]

/-- A map of `Assoc` with one-point fibres is coCartesian over the finite pointed sets. -/
theorem isCocartesianOver_toFinPointed {m n : Assoc} (f : m ⟶ n)
    (hf : FinPointed.inert (Ass.toFinPointed.map f)) : IsCocartesianOver Ass.toFinPointed f := by
  intro z g w hw
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := (LMCocartesian.isStronglyCocartesian_iff _ f).1
    (AssCocartesian.isStronglyCocartesian_of_inert f hf) g w hw
  exact ⟨h, ⟨h₂, h₁⟩, fun k hk => hu k hk.symm⟩

/-- The element `i` is the only one that the map `ρⁱ` keeps. -/
theorem proj_comp_eq_some_iff {m n : ℕ} (α : FinPointed.of m ⟶ FinPointed.of n) (i : Fin n)
    (k : Fin m) (j : Fin 1) : (α ≫ FinPointed.proj n i).hom.toFun (some k) = some j ↔
      α.hom.toFun (some k) = some i := by
  change (α.hom.toFun (some k)).bind (fun l => if l = i then some 0 else none) = some j ↔ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  cases α.hom.toFun (some k) with
  | none => simp
  | some l => by_cases h : l = i <;> simp [h]

/-- An object of `Assoc` is the relative product of its elements. -/
theorem isProductOver_assocProj (n : ℕ) :
    IsProductOver Ass.toFinPointed (assocProj n) := by
  intro z α g hg
  have h (i : Fin n) : α ≫ FinPointed.proj n i = (g i).toFinPointed := hg i
  have h' (f : Ass.Hom z n) (i : Fin n) (j : Fin 1) :
      Ass.Hom.fibre (CategoryStruct.comp (obj := Assoc) f (assocProj n i)) j = f.fibre i :=
    List.flatMap_singleton f.fibre i
  let f : Ass.Hom z n := ⟨α, fun i => (g i).fibre 0, fun i => (g i).nodup 0, fun k i =>
    ((g i).mem_fibre k 0).trans ((h i).symm ▸ proj_comp_eq_some_iff α i k 0)⟩
  refine ⟨f, ⟨rfl, fun i => Ass.Hom.ext (h i) (funext fun j => ?_)⟩, fun k hk =>
    Ass.Hom.ext hk.1 (funext fun i => ?_)⟩
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    exact h' f i 0
  · exact (h' k i 0).symm.trans (congrArg (fun l : Ass.Hom z 1 => l.fibre 0) (hk.2 i))

end Assoc

namespace Planar

open PlanarOperators

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] {x y : PlanarOperators C}

/-- If the components of `f` are isomorphisms, a tensor product over the fibres of a composite
`f ≫ w` is the tensor product of the targets of `f` over the fibres of `w`. -/
def targetIso {f : x ⟶ y} (φ : ∀ j, listTensor x.obj (f.base.fibre j) ≅ y.obj j) {m : ℕ}
    (w : assocOf y.n ⟶ assocOf m) (k : Fin m) :
    listTensor x.obj (Ass.Hom.fibre ((f.base : assocOf x.n ⟶ assocOf y.n) ≫ w) k) ≅
      listTensor y.obj (w.fibre k) :=
  PlanarCoherence.regroup x.obj f.base.fibre (w.fibre k) ≪≫ listTensorMapIso φ _

/-- A composite with a morphism whose components are isomorphisms. -/
theorem comp_eq_of_iso {f : x ⟶ y} {φ : ∀ j, listTensor x.obj (f.base.fibre j) ≅ y.obj j}
    (hφ : ∀ j, f.comp j = (φ j).hom) {z : PlanarOperators C} (w : assocOf y.n ⟶ assocOf z.n)
    (h : ∀ k, listTensor y.obj (w.fibre k) ⟶ z.obj k) : f ≫ (⟨w, h⟩ : y ⟶ z) =
      ⟨(f.base : assocOf x.n ⟶ assocOf y.n) ≫ w, fun k => (targetIso φ w k).hom ≫ h k⟩ := by
  refine congrArg (Hom.mk _) (funext fun k => ?_)
  change (PlanarCoherence.regroup x.obj f.base.fibre _).hom ≫ listTensorMap f.comp _ ≫ h k =
    ((PlanarCoherence.regroup x.obj f.base.fibre _).hom ≫ (listTensorMapIso φ _).hom) ≫ h k
  rw [listTensorMapIso_hom, funext hφ, Category.assoc]

/-- A morphism of the category of operators whose components are isomorphisms is coCartesian. -/
theorem isCocartesianOver_of_iso {f : x ⟶ y} (φ : ∀ j, listTensor x.obj (f.base.fibre j) ≅ y.obj j)
    (hφ : ∀ j, f.comp j = (φ j).hom) : IsCocartesianOver (forget C) f := by
  rintro z ⟨g₁, g₂⟩ w hw
  change assocOf y.n ⟶ assocOf z.n at w
  obtain rfl : (f.base : assocOf x.n ⟶ assocOf y.n) ≫ w = g₁ := hw
  refine ⟨⟨w, fun k => (targetIso φ w k).inv ≫ g₂ k⟩, ⟨rfl, (comp_eq_of_iso hφ _ _).trans
    (congrArg _ (funext fun k => Iso.hom_inv_id_assoc _ _))⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ ⟨hh, hh'⟩
  obtain rfl : h₁ = w := hh
  refine congrArg _ (funext fun k => (Iso.eq_inv_comp _).2 ?_)
  have h := (comp_eq_of_iso hφ h₁ h₂).symm.trans hh'
  injection h with _ h
  exact congrFun h k

/-- The morphism from a family to its `i`-th object. -/
def component (x : PlanarOperators C) (i : Fin x.n) :
    x ⟶ (⟨1, fun _ => x.obj i⟩ : PlanarOperators C) :=
  ⟨assocProj x.n i, fun _ => (ρ_ (x.obj i)).hom⟩

/-- The tensor product over the fibre of a composite `α ≫ ρⁱ` is the tensor product over the `i`-th
fibre of `α`. -/
def fibreIso {n m : ℕ} (α : assocOf n ⟶ assocOf m) (X : Fin n → C) (i : Fin m) (j : Fin 1) :
    listTensor X (Ass.Hom.fibre (α ≫ assocProj m i) j) ≅ listTensor X (α.fibre i) :=
  PlanarCoherence.regroup X α.fibre [i] ≪≫ ρ_ (listTensor X (α.fibre i))

/-- The composite of a morphism with the morphism to the `i`-th object has the `i`-th component. -/
theorem comp_component {z : PlanarOperators C} (α : assocOf z.n ⟶ assocOf x.n)
    (f : ∀ i, listTensor z.obj (α.fibre i) ⟶ x.obj i) (i : Fin x.n) :
    (⟨α, f⟩ : z ⟶ x) ≫ component x i =
      ⟨α ≫ assocProj x.n i, fun j => (fibreIso α z.obj i j).hom ≫ f i⟩ := by
  have h {A B T : C} (p : T ⟶ A ⊗ 𝟙_ C) (q : A ⟶ B) :
      p ≫ (q ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ B).hom = (p ≫ (ρ_ A).hom) ≫ q := by simp
  exact congrArg (Hom.mk _) (funext fun _ => h _ _)

/-- A morphism over a given map consists of this map and components. -/
theorem exists_comp_eq (f : x ⟶ y) {b : assocOf x.n ⟶ assocOf y.n} (h : b = f.base) :
    ∃ c : ∀ j, listTensor x.obj (b.fibre j) ⟶ y.obj j, f = ⟨b, c⟩ := by
  subst h
  exact ⟨f.comp, rfl⟩

/-- A family is the relative product of its objects. -/
theorem isProductOver_component (x : PlanarOperators C) :
    IsProductOver (forget C) (component x) := by
  intro z α g hg
  change assocOf z.n ⟶ assocOf x.n at α
  choose g' hg' using fun i => exists_comp_eq (g i) (hg i)
  refine ⟨⟨α, fun i => (fibreIso α z.obj i 0).inv ≫ g' i 0⟩, ⟨rfl, fun i => ?_⟩, ?_⟩
  · rw [hg' i]
    refine (comp_component _ _ i).trans (congrArg _ (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact Iso.hom_inv_id_assoc _ _
  · rintro ⟨f₁, f₂⟩ ⟨hf, hf'⟩
    obtain rfl : f₁ = α := hf
    refine congrArg _ (funext fun i => (Iso.eq_inv_comp _).2 ?_)
    have h := (comp_component f₁ f₂ i).symm.trans ((hf' i).trans (hg' i))
    injection h with _ h
    exact congrFun h 0

/-- The morphism from a family to its `i`-th object is coCartesian. -/
theorem isCocartesianOver_component (x : PlanarOperators C) (i : Fin x.n) :
    IsCocartesianOver (forget C) (component x i) :=
  isCocartesianOver_of_iso (fun _ => ρ_ (x.obj i)) fun _ => rfl

/-- A family with one member is given by an object. -/
theorem exists_eq_single (h : (forget C).obj x = assocOf 1) : ∃ Y : C, x = ⟨1, fun _ => Y⟩ := by
  obtain ⟨n, Y⟩ := x
  obtain rfl : n = 1 := h
  exact ⟨Y 0, congrArg (PlanarOperators.mk 1) (funext fun j => congrArg Y (Subsingleton.elim j 0))⟩

variable (Q : ObjectProperty C) [Q.IsMonoidal]

/-- The families of objects of a monoidal full subcategory. -/
abbrev families : ObjectProperty (PlanarOperators C) := fun x => ∀ i, Q (x.obj i)

/-- Every map of `Assoc` has a coCartesian lift: the ordered tensor products over its fibres. -/
theorem exists_lift_forget (x : (families Q).FullSubcategory) {b : Assoc}
    (α : assocOf x.obj.n ⟶ b) : ∃ (y : (families Q).FullSubcategory) (hy : y.obj.n = b) (f : x ⟶ y),
      ((families Q).ι ⋙ forget C).map f = α ≫ eqToHom hy.symm ∧
        IsCocartesianOver ((families Q).ι ⋙ forget C) f :=
  ⟨⟨⟨b, fun j => listTensor x.obj.obj (α.fibre j)⟩, fun _ => prop_listTensor Q x.property _⟩, rfl,
    ObjectProperty.homMk ⟨α, fun _ => 𝟙 _⟩, (Category.comp_id _).symm,
    (isCocartesianOver_of_iso (fun _ => Iso.refl _) fun _ => rfl).full⟩

/-- The families of objects of a monoidal full subcategory form an ∞-operad. -/
theorem isInfinityOperad_forget :
    IsInfinityOperad (projection (((families Q).ι ⋙ forget C) ⋙ Ass.toFinPointed)) := by
  let P := (families Q).ι ⋙ forget C
  let e (x : (families Q).FullSubcategory) (i : Fin x.obj.n) :
      x ⟶ (⟨⟨1, fun _ => x.obj.obj i⟩, fun _ => x.property i⟩ : (families Q).FullSubcategory) :=
    ObjectProperty.homMk (component x.obj i)
  have hc (x) (i) : IsCocartesianOver (P ⋙ Ass.toFinPointed) (e x i) :=
    (isCocartesianOver_component x.obj i).full.over_comp (isCocartesianOver_toFinPointed _
      (FinPointed.inert_proj x.obj.n i))
  refine isInfinityOperad_projection (fun x b α hα => ?_) (fun x => ⟨_, fun _ => rfl, e x,
    (isProductOver_component x.obj).full.over_comp (isProductOver_assocProj x.obj.n),
      fun i => ⟨hc x i, (Category.comp_id _).symm⟩⟩) fun n y hy => ?_
  · let y : (families Q).FullSubcategory := ⟨⟨b, fun j => listTensor x.obj.obj
      ((Ass.ofInert α).fibre j)⟩, fun _ => prop_listTensor Q x.property _⟩
    let f : x ⟶ y := ObjectProperty.homMk ⟨Ass.ofInert α, fun _ => 𝟙 _⟩
    have hf : IsCocartesianOver (forget C) f.hom :=
      isCocartesianOver_of_iso (fun _ => Iso.refl _) fun _ => rfl
    exact ⟨y, rfl, f, (Category.comp_id _).symm,
      hf.full.over_comp (isCocartesianOver_toFinPointed _ hα)⟩
  · obtain ⟨Y, hY, rfl⟩ : ∃ (Y : Fin n → C) (hY : ∀ i, Q (Y i)),
        y = fun i => ⟨⟨1, fun _ => Y i⟩, fun _ => hY i⟩ := by
      choose Y hY using fun i => exists_eq_single (x := (y i).obj) (hy i)
      exact ⟨Y, fun i => (hY i ▸ (y i).property : families Q _) 0,
        funext fun i => ObjectProperty.FullSubcategory.ext (hY i)⟩
    let x : (families Q).FullSubcategory := ⟨⟨n, Y⟩, hY⟩
    exact ⟨x, rfl, e x, fun i => ⟨hc x i, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

/-- **The families of objects of a monoidal full subcategory form a monoidal ∞-category.** -/
theorem isMonoidalInfinityCategory :
    IsMonoidalInfinityCategory (projection ((families Q).ι ⋙ forget C)) :=
  ⟨isCocartesianFibration_projection _ (exists_lift_forget Q), isInfinityOperad_forget Q,
    fun _ he => ⟨he.1, AssCocartesian.isCocartesianEdge_assProj _ he.1⟩⟩

end Planar

end ComplementaryLemmas.OperatorNerve
