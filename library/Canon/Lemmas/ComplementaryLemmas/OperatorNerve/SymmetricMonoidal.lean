import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.InfinityOperad
import Canon.Lemmas.ComplementaryLemmas.OperatorNerve.ListTensor

/-!
# The symmetric monoidal ∞-category of a symmetric monoidal category

The category of operators of a symmetric monoidal category has the finite families of objects as
objects. A morphism is a map of finite pointed sets and, for each target, a morphism from the tensor
product over the fibre. Morphisms whose components are isomorphisms are coCartesian, so the nerve of
this category is a symmetric monoidal ∞-category (`isSymmetricMonoidalInfinityCategory`).
-/

universe v w

open CategoryTheory MonoidalCategory SSet SymmetricOperators

namespace ComplementaryLemmas.OperatorNerve

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {x y : SymmetricOperators C}

/-- If the components of `f` are isomorphisms, a tensor product over the fibres of a composite
`f ≫ w` is the tensor product of the targets of `f` over the fibres of `w`. -/
def targetIso {f : x ⟶ y} (φ : ∀ j, fibreTensor f.base x.obj j ≅ y.obj j) {m : ℕ}
    (w : FinPointed.of y.n ⟶ FinPointed.of m) (k : Fin m) :
    fibreTensor (f.base ≫ w) x.obj k ≅ fibreTensor w y.obj k :=
  regroup f.base w x.obj k ≪≫ listTensorMapIso φ _

/-- A composite with a morphism whose components are isomorphisms. -/
theorem comp_eq_of_iso {f : x ⟶ y} {φ : ∀ j, fibreTensor f.base x.obj j ≅ y.obj j}
    (hφ : ∀ j, f.comp j = (φ j).hom) {z : SymmetricOperators C}
    (w : FinPointed.of y.n ⟶ FinPointed.of z.n) (h : ∀ k, fibreTensor w y.obj k ⟶ z.obj k) :
    f ≫ (⟨w, h⟩ : y ⟶ z) = ⟨f.base ≫ w, fun k => (targetIso φ w k).hom ≫ h k⟩ := by
  refine Hom.ext rfl (heq_of_eq (funext fun k => ?_))
  change (regroup f.base w x.obj k).hom ≫ listTensorMap f.comp _ ≫ h k =
    ((regroup f.base w x.obj k).hom ≫ (listTensorMapIso φ _).hom) ≫ h k
  rw [listTensorMapIso_hom, funext hφ, Category.assoc]

/-- A morphism of the category of operators whose components are isomorphisms is coCartesian. -/
theorem isCocartesianOver_of_iso {f : x ⟶ y} (φ : ∀ j, fibreTensor f.base x.obj j ≅ y.obj j)
    (hφ : ∀ j, f.comp j = (φ j).hom) : IsCocartesianOver (forget C) f := by
  rintro z ⟨g₁, g₂⟩ w hw
  change FinPointed.of y.n ⟶ FinPointed.of z.n at w
  obtain rfl : f.base ≫ w = g₁ := hw
  refine ⟨⟨w, fun k => (targetIso φ w k).inv ≫ g₂ k⟩, ⟨rfl, (comp_eq_of_iso hφ _ _).trans
    (congrArg _ (funext fun k => Iso.hom_inv_id_assoc _ _))⟩, ?_⟩
  rintro ⟨h₁, h₂⟩ ⟨hh, hh'⟩
  obtain rfl : h₁ = w := hh
  refine congrArg _ (funext fun k => (Iso.eq_inv_comp _).2 ?_)
  have h := (comp_eq_of_iso hφ h₁ h₂).symm.trans hh'
  injection h with _ h
  exact congrFun h k

/-- Every map of finite pointed sets has a coCartesian lift: the tensor products over its fibres. -/
theorem exists_lift_forget (x : SymmetricOperators C) {b : FinPointed} (α : (forget C).obj x ⟶ b) :
    ∃ (y : SymmetricOperators C) (hy : (forget C).obj y = b) (f : x ⟶ y),
      (forget C).map f = α ≫ eqToHom hy.symm ∧ IsCocartesianOver (forget C) f :=
  ⟨⟨b, fibreTensor α x.obj⟩, rfl, ⟨α, fun _ => 𝟙 _⟩, (Category.comp_id _).symm,
    isCocartesianOver_of_iso (fun _ => Iso.refl _) fun _ => rfl⟩

/-- The fibre of the map that keeps one element. -/
theorem fibreList_proj {n : ℕ} (i : Fin n) (j : Fin 1) :
    FinPointed.fibreList (FinPointed.proj n i) j = [i] := by
  have h : ∀ k : Fin n, decide ((FinPointed.proj n i).hom.toFun (some k) = some j) =
      decide (k = i) := fun k => by
    by_cases h : k = i <;> simp [FinPointed.proj, FinPointed.ofPartial, h, Subsingleton.elim j 0]
  rw [FinPointed.fibreList, funext h, List.filter_eq,
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange i)]
  rfl

/-- The morphism from a family to its `i`-th object. -/
def component (x : SymmetricOperators C) (i : Fin x.n) :
    x ⟶ (⟨1, fun _ => x.obj i⟩ : SymmetricOperators C) :=
  ⟨FinPointed.proj x.n i, fun j => (singletonIso x.obj (fibreList_proj i j)).hom⟩

/-- The tensor product over the fibre of a composite `α ≫ ρⁱ` is the tensor product over the `i`-th
fibre of `α`. -/
def fibreIso {n m : ℕ} (α : FinPointed.of n ⟶ FinPointed.of m)
    (X : Fin n → C) (i : Fin m) (j : Fin 1) :
    fibreTensor (α ≫ FinPointed.proj m i) X j ≅ fibreTensor α X i :=
  regroup α (FinPointed.proj m i) X j ≪≫ singletonIso (fibreTensor α X) (fibreList_proj i j)

/-- The composite of a morphism with the morphism to the `i`-th object has the `i`-th component. -/
theorem comp_component {z : SymmetricOperators C} (α : FinPointed.of z.n ⟶ FinPointed.of x.n)
    (f : ∀ i, fibreTensor α z.obj i ⟶ x.obj i) (i : Fin x.n) :
    (⟨α, f⟩ : z ⟶ x) ≫ component x i =
      ⟨α ≫ FinPointed.proj x.n i, fun j => (fibreIso α z.obj i j).hom ≫ f i⟩ := by
  refine Hom.ext rfl (heq_of_eq (funext fun j => ?_))
  change (regroup α (FinPointed.proj x.n i) z.obj j).hom ≫ listTensorMap f _ ≫
    (singletonIso x.obj (fibreList_proj i j)).hom =
      ((regroup α (FinPointed.proj x.n i) z.obj j).hom ≫
      (singletonIso (fibreTensor α z.obj) (fibreList_proj i j)).hom) ≫ f i
  rw [listTensorMap_comp_singletonIso, Category.assoc]

/-- A morphism over a given map consists of this map and components. -/
theorem exists_comp_eq (f : x ⟶ y) {b : FinPointed.of x.n ⟶ FinPointed.of y.n} (h : b = f.base) :
    ∃ c : ∀ j, fibreTensor b x.obj j ⟶ y.obj j, f = ⟨b, c⟩ := by
  subst h
  exact ⟨f.comp, rfl⟩

/-- A family is the relative product of its objects. -/
theorem isProductOver_component (x : SymmetricOperators C) :
    IsProductOver (forget C) (component x) := by
  intro z α g hg
  change FinPointed.of z.n ⟶ FinPointed.of x.n at α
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
theorem isCocartesianOver_component (x : SymmetricOperators C) (i : Fin x.n) :
    IsCocartesianOver (forget C) (component x i) :=
  isCocartesianOver_of_iso (fun j => singletonIso x.obj (fibreList_proj i j)) fun _ => rfl

/-- A family with one member is given by an object. -/
theorem exists_eq_single (h : (forget C).obj x = FinPointed.of 1) :
    ∃ Y : C, x = ⟨1, fun _ => Y⟩ := by
  obtain ⟨n, Y⟩ := x
  obtain rfl : n = 1 := h
  exact ⟨Y 0, congrArg (mk 1) (funext fun j =>
    congrArg Y (Subsingleton.elim j 0))⟩

variable (C) in
/-- **The nerve of the category of operators of a symmetric monoidal category is a symmetric
monoidal ∞-category.** -/
theorem isSymmetricMonoidalInfinityCategory :
    IsSymmetricMonoidalInfinityCategory (projection (forget C)) := by
  refine ⟨isCocartesianFibration_projection _ exists_lift_forget, isInfinityOperad_projection
    (fun x _ α _ => exists_lift_forget x α) (fun x => ⟨fun i => ⟨1, fun _ => x.obj i⟩, fun _ => rfl,
      component x, isProductOver_component x, fun i => ⟨isCocartesianOver_component x i,
        (Category.comp_id _).symm⟩⟩) fun n y hy => ?_⟩
  choose Y hY using fun i => exists_eq_single (hy i)
  obtain rfl : y = fun i => ⟨1, fun _ => Y i⟩ := funext hY
  exact ⟨⟨n, Y⟩, rfl, component ⟨n, Y⟩, fun i => ⟨isCocartesianOver_component ⟨n, Y⟩ i,
    ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

section Full

variable (Q : ObjectProperty C) [Q.IsMonoidal]

/-- The families of objects of a monoidal full subcategory. -/
abbrev families : ObjectProperty (SymmetricOperators C) := fun x => ∀ i, Q (x.obj i)

/-- **The families of objects of a monoidal full subcategory form a symmetric monoidal
∞-category.** -/
theorem isSymmetricMonoidalInfinityCategory_families :
    IsSymmetricMonoidalInfinityCategory (projection ((families Q).ι ⋙ forget C)) := by
  let P := (families Q).ι ⋙ forget C
  have hl (x : (families Q).FullSubcategory) {b : FinPointed} (α : P.obj x ⟶ b) :
      ∃ (y : (families Q).FullSubcategory) (hy : P.obj y = b) (f : x ⟶ y),
        P.map f = α ≫ eqToHom hy.symm ∧ IsCocartesianOver P f :=
    ⟨⟨⟨b, fibreTensor α x.obj.obj⟩, fun _ => prop_listTensor Q x.property _⟩, rfl,
      ObjectProperty.homMk ⟨α, fun _ => 𝟙 _⟩, (Category.comp_id _).symm,
      (isCocartesianOver_of_iso (fun _ => Iso.refl _) fun _ => rfl).full⟩
  let e (x : (families Q).FullSubcategory) (i : Fin x.obj.n) :
      x ⟶ (⟨⟨1, fun _ => x.obj.obj i⟩, fun _ => x.property i⟩ : (families Q).FullSubcategory) :=
    ObjectProperty.homMk (component x.obj i)
  have hc (x) (i) : IsCocartesianOver P (e x i) := (isCocartesianOver_component x.obj i).full
  refine ⟨isCocartesianFibration_projection _ hl, isInfinityOperad_projection
    (fun x _ α _ => hl x α) (fun x => ⟨_, fun _ => rfl, e x, (isProductOver_component x.obj).full,
      fun i => ⟨hc x i, (Category.comp_id _).symm⟩⟩) fun n y hy => ?_⟩
  obtain ⟨Y, hY, rfl⟩ : ∃ (Y : Fin n → C) (hY : ∀ i, Q (Y i)),
      y = fun i => ⟨⟨1, fun _ => Y i⟩, fun _ => hY i⟩ := by
    choose Y hY using fun i => exists_eq_single (x := (y i).obj) (hy i)
    exact ⟨Y, fun i => (hY i ▸ (y i).property : families Q _) 0,
      funext fun i => ObjectProperty.FullSubcategory.ext (hY i)⟩
  let x : (families Q).FullSubcategory := ⟨⟨n, Y⟩, hY⟩
  exact ⟨x, rfl, e x, fun i => ⟨hc x i, ((Category.id_comp _).trans (Category.comp_id _)).symm⟩⟩

end Full

end ComplementaryLemmas.OperatorNerve
