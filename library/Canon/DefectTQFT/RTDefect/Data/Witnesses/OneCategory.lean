import Canon.DefectTQFT.RTDefect.Data.Part
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.FoldedProduct
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.FurtherTheory.DefectMap.Composite
import Canon.Lemmas.FurtherTheory.RTDefect.RegionLines
import Canon.Lemmas.FurtherNotions.RTDefect.SourceLines

/-!
# The defect data of one category

If all regions carry one ribbon category `C`, surfaces can be labelled by the Δ-separable symmetric
Frobenius algebras of `C` and lines by the cyclic multimodules over lists of such algebras with
signs, as Carqueville, Runkel and Schaumann do.  These defect data are a part of those of every
family with the member `C`: the algebra `A` is the wall `A ⊠ 1` from the region to itself.

* `DefectTQFT.RTDefect.categoryData B`: the defect data of the ribbon category `B`.
* `DefectTQFT.RTDefect.categoryMap`: their labels as labels of a family.
* `DefectTQFT.RTDefect.mapLabel_categoryAdjacency`: the spheres of the labels are the same.
* `DefectTQFT.RTDefect.categoryPart`: their labels among those with the walls `A ⊠ 1` alone.
* `DefectTQFT.RTDefect.exists_categoryLine`: the lines at these walls are those of the category.
* `DefectTQFT.RTDefect.injective_algebraWall`: different algebras have different walls.
* `DefectTQFT.RTDefect.exists_regionLabels`: inside one region there are no other labels, up to the
  names of the algebras.
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open StratifiedComplex FurtherTheory.RTDefect FurtherNotions.RTDefect

section OneCategory

variable {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k)

/-- Two changes of labels one after the other, for classes. -/
theorem mapLabel_mapLabel {L L' L'' : Fin 4 → Type (v + 1)} (f : ∀ i, L i → L' i)
    (g : ∀ i, L' i → L'' i) {c : ℕ} (K : Class L c) :
    (K.mapLabel f).mapLabel g = K.mapLabel fun i x => g i (f i x) := by
  obtain ⟨K⟩ := K
  exact congrArg Class.mk (FurtherTheory.mapLabel_mapLabel f g K)

/-- The pivotal structure of the twist. -/
@[instance_reducible]
def categoryPivotal : PivotalCategoryB B.Obj :=
  twistPivotal B.twist B.isRibbon.1

attribute [local instance] categoryPivotal

/-- A label of lines over the algebras of one category: a list of Δ-separable symmetric Frobenius
algebras with signs and a cyclic multimodule over it. -/
structure CategoryLine where
  /-- The number of surfaces at the line. -/
  size : ℕ
  /-- Their algebras and signs. -/
  list : Fin size → SymmetricFrobeniusAlgebra B.Obj × ℤˣ
  /-- The multimodule. -/
  multimodule : CyclicMultimodule B (fun A => ⟨A.obj⟩) list

/-- The labels of strata: one for regions, algebras for surfaces, multimodules for lines and none
for points. -/
def categoryLabel : Fin 4 → Type (v + 1)
  | 0 => PEmpty
  | 1 => CategoryLine B
  | 2 => SymmetricFrobeniusAlgebra B.Obj
  | 3 => PUnit

/-- The region is on both sides of a surface, and around a line are the surfaces of its list. -/
def categoryAdjacency : ∀ i : Fin 3, categoryLabel B i.castSucc → ℤˣ →
    Class (categoryLabel B) (i + 1)
  | 0, x, _ => x.elim
  | 1, (x : CategoryLine B), ε =>
    let S : StratifiedComplex (categoryLabel B) 2 := circleSphere x.list fun _ => PUnit.unit
    if ε = 1 then .mk S.reverse else .mk S
  | 2, _, ε =>
    let S : StratifiedComplex (categoryLabel B) 3 := twoPointSphere PUnit.unit PUnit.unit
    if ε = 1 then .mk S else .mk S.reverse

/-- **The defect data of one ribbon category.** -/
def categoryData : DefectData.{v + 1} 3 where
  Label := categoryLabel B
  adjacency := categoryAdjacency B
  adjacency_neg i x := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x => exact congrArg Class.mk (reverse_reverse _).symm
    | 2, x => rfl
  exists_isDefectSphere i x ε := by
    match i, x with
    | 0, x => exact x.elim
    | 1, x =>
      have h : IsDefectSphere (categoryAdjacency B) (i := 1)
          (circleSphere (L := categoryLabel B) (CategoryLine.list x) fun _ => PUnit.unit) :=
        isDefectSphere_circleSphere (categoryAdjacency B) (fun _ => PUnit.unit)
          (fun _ => PUnit.unit) (fun _ => rfl) fun _ => ⟨rfl, rfl⟩
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, h.reverse⟩
      · exact ⟨_, (if_neg hε).symm, h⟩
    | 2, x =>
      have h : IsDefectSphere (categoryAdjacency B) (i := 2)
          (twoPointSphere (L := categoryLabel B) PUnit.unit PUnit.unit) :=
        isDefectSphere_twoPointSphere _ _ _
      by_cases hε : ε = 1
      · exact ⟨_, (if_pos hε).symm, h⟩
      · exact ⟨_, (if_neg hε).symm, h.reverse⟩

end OneCategory

section Walls

open MonObj ComonObj
open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

/-- A Frobenius structure is determined by its product, coproduct and counit. -/
theorem frobeniusObj_ext {C : Type*} [Category* C] [MonoidalCategory C] {X : C}
    {F₁ F₂ : FrobeniusObj X} (hm : F₁.mul = F₂.mul) (hc : F₁.comul = F₂.comul)
    (he : F₁.counit = F₂.counit) : F₁ = F₂ := by
  obtain @⟨m₁, c₁, _, _⟩ := F₁
  obtain @⟨m₂, c₂, _, _⟩ := F₂
  obtain rfl : m₁ = m₂ := MonObj.ext _ _ hm
  obtain ⟨_, _, _, _⟩ := c₁
  obtain ⟨_, _, _, _⟩ := c₂
  cases hc
  cases he
  rfl

/-- In a Deligne product a Frobenius structure is determined by its pairing with that of another
object whose structure morphisms do not vanish. -/
theorem frobenius_pairing_injective {k : Type*} [Field k] {C D E : Type*} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [Category.{v} D] [Preadditive D] [Linear k D]
    [MonoidalCategory D] [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
    {T : C × D ⥤ E} [T.Monoidal] (hT : IsDeligneProduct k T) (X : C) (Y : D) [FrobeniusObj Y]
    (hm : μ[Y] ≠ 0) (hc : Δ[Y] ≠ 0) (he : ε[Y] ≠ 0) :
    Function.Injective fun _ : FrobeniusObj X =>
      letI := prodFrobenius X Y
      FrobeniusObj.map T (X, Y) := fun _ _ h =>
  frobeniusObj_ext
    (hT.eq_of_map_eq hm ((cancel_epi (Functor.LaxMonoidal.μ T (X, Y) (X, Y))).1
      (congrArg (fun F : FrobeniusObj (T.obj (X, Y)) => F.mul) h)))
    (hT.eq_of_map_eq hc ((cancel_mono (Functor.OplaxMonoidal.δ T (X, Y) (X, Y))).1
      (congrArg (fun F : FrobeniusObj (T.obj (X, Y)) => F.comul) h)))
    (hT.eq_of_map_eq he ((cancel_mono (Functor.OplaxMonoidal.η T)).1
      (congrArg (fun F : FrobeniusObj (T.obj (X, Y)) => F.counit) h)))

end Walls

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)]
  [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)) (h : ∀ i, IsRibbon (θ i))
  (r : ι)

attribute [local instance] regionPivotal

omit [∀ i, MonoidalLinear k (C i)] in
/-- Different algebras have different walls if the product keeps the objects of the region apart. -/
theorem injective_algebraWall
    (hP : Function.Injective fun X : C r => (P r r).pairing.obj (X, 𝟙_ (C r))) :
    Function.Injective (algebraWall P h r) := by
  let _ := twistPivotal (θ r) (h r).1
  rintro @⟨X, F, hX⟩ @⟨Y, G, hY⟩ e
  have e' := eq_of_heq (WallLabel.mk.inj e).2.2
  obtain rfl : X = Y := hP (congrArg SurfaceLabel.obj e')
  let T : C r × RevBraided (C r) ⥤ (P r r).carrier := (P r r).pairing
  let _ : T.Monoidal := (P r r).pairingMonoidal
  have hT : IsDeligneProduct k T := (P r r).isDeligneProduct
  let _ : FrobeniusObj (𝟙_ (RevBraided (C r))) := FrobeniusObj.instTensorUnit
  obtain rfl : F = G := by
    by_cases h0 : 𝟙 (𝟙_ (C r)) = 0
    · have hs (Z W : C r) (f g : Z ⟶ W) : f = g := by
        have hZ : 𝟙 Z = 0 := by
          rw [← (λ_ Z).inv_hom_id, ← Category.id_comp (λ_ Z).hom, ← id_whiskerRight, h0]
          simp
        rw [← Category.id_comp f, ← Category.id_comp g, hZ, Limits.zero_comp, Limits.zero_comp]
      exact frobeniusObj_ext (hs _ _ _ _) (hs _ _ _ _) (hs _ _ _ _)
    · refine frobenius_pairing_injective hT X (𝟙_ (RevBraided (C r))) (fun h => h0 ?_)
        (fun h => h0 ?_) h0 (eq_of_heq (SurfaceLabel.mk.inj e').2)
      · have h' : (λ_ (𝟙_ (C r))).hom = 0 := h
        rw [← (λ_ (𝟙_ (C r))).inv_hom_id, h', Limits.comp_zero]
      · have h' : (λ_ (𝟙_ (C r))).inv = 0 := h
        rw [← (λ_ (𝟙_ (C r))).inv_hom_id, h', Limits.zero_comp]
  rfl

/-- The line of the family that a line of one of its categories is: it has the same object, and its
surfaces are the walls `A ⊠ 1`. -/
def categoryMapLine (hP : Function.Injective (algebraWall P h r))
    (x : CategoryLine (regionCat (k := k) r (h r))) : LineLabel P E :=
  let _ := twistPivotal (θ r) (h r).1
  let S := insideRegions r x.size
  have hr : r ∈ S := mem_insideRegions r x.size
  have hE : IsRibbon (regionProduct E S).twist := isRibbon_regionProduct _ fun _ => h _
  let F : C r ⥤ (regionRibbon E S hE).Obj := regionFunctor E S hr
  let w (A : SymmetricFrobeniusAlgebra (C r)) : WallAmong P S := ⟨algebraWall P h r A, hr, hr⟩
  let alg (A : SymmetricFrobeniusAlgebra (C r)) : Mon (regionRibbon E S hE).Obj :=
    ⟨((w A).algebra E hE).obj⟩
  let M : CyclicMultimodule (regionRibbon E S hE) alg x.list :=
    x.multimodule.map F (twist_factorFunctor E _ _ _) fun A : SymmetricFrobeniusAlgebra (C r) =>
      (pairOneIso F F (P r r) _ (wallFunctorIso P E S hr hr)
        (isMonoidal_wallFunctorIso P E S hr hr) ⟨A.obj⟩).hom
  regionLine hE (fun i => (w (x.list i).1, (x.list i).2))
    (rename w (fun _ _ h => hP (congrArg Subtype.val h)) M)

variable (θ) in
/-- The labels of the family. -/
abbrev familyLabel : Fin 4 → Type (v + 1) :=
  rtLabels P E (InvariantState P E)

/-- Their spheres. -/
abbrev familyAdjacency : ∀ i : Fin 3, familyLabel θ P E i.castSucc → ℤˣ →
    Class (familyLabel θ P E) (i + 1) :=
  drawnAdjacency P E fun x : InvariantState P E => x.1.1

/-- The labels of one category as labels of the family. -/
def categoryMap (hP : Function.Injective (algebraWall P h r)) :
    ∀ i, categoryLabel (regionCat (k := k) r (h r)) i → familyLabel θ P E i
  | 0, x => x.elim
  | 1, x => categoryMapLine P E h r hP x
  | 2, A => algebraWall P h r A
  | 3, _ => r

/-- The spheres of the labels of one category are those of the family. -/
theorem mapLabel_categoryAdjacency (hP : Function.Injective (algebraWall P h r)) (i : Fin 3)
    (x : categoryLabel (regionCat (k := k) r (h r)) i.castSucc) (ε : ℤˣ) :
    (categoryAdjacency (regionCat (k := k) r (h r)) i x ε).mapLabel (categoryMap P E h r hP) =
      familyAdjacency P E i (categoryMap P E h r hP _ x) ε := by
  match i, x with
  | 0, x => exact x.elim
  | 1, x =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact congrArg Class.mk ((mapLabel_reverse _ _).trans
        (congrArg StratifiedComplex.reverse (mapLabel_circleSphere _ _ _)))
    · exact congrArg Class.mk (mapLabel_circleSphere _ _ _)
  | 2, x =>
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact congrArg Class.mk (mapLabel_twoPointSphere _ _ _)
    · exact congrArg Class.mk ((mapLabel_reverse _ _).trans
        (congrArg StratifiedComplex.reverse (mapLabel_twoPointSphere _ _ _)))

/-- The labels of one category as labels of the family with the walls `A ⊠ 1` alone. -/
def categoryPart (hP : Function.Injective (algebraWall P h r)) :
    ∀ i, categoryLabel (regionCat (k := k) r (h r)) i →
      labelsWith P E (Set.range (algebraWall P h r)) i
  | 0, x => x.elim
  | 1, x => ⟨categoryMapLine P E h r hP x, fun _ => ⟨_, rfl⟩⟩
  | 2, A => ⟨algebraWall P h r A, A, rfl⟩
  | 3, _ => ⟨r, trivial⟩

theorem coe_categoryPart (hP : Function.Injective (algebraWall P h r)) (i : Fin 4)
    (x : categoryLabel (regionCat (k := k) r (h r)) i) :
    (categoryPart P E h r hP i x).1 = categoryMap P E h r hP i x :=
  match i, x with
  | 0, x => x.elim
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- Their spheres are the same, too. -/
theorem mapLabel_categoryPart (hP : Function.Injective (algebraWall P h r)) (i : Fin 3)
    (x : categoryLabel (regionCat (k := k) r (h r)) i.castSucc) (ε : ℤˣ) :
    (categoryAdjacency (regionCat (k := k) r (h r)) i x ε).mapLabel
        (fun i x => (categoryPart P E h r hP i x).1) =
      familyAdjacency P E i (categoryPart P E h r hP _ x).1 ε := by
  have hc : (fun i x => (categoryPart P E h r hP i x).1) = categoryMap P E h r hP :=
    funext fun i => funext (coe_categoryPart P E h r hP i)
  rw [hc, mapLabel_categoryAdjacency, coe_categoryPart]

variable {P E} in
/-- Every line at walls `A ⊠ 1` inside a region is a cyclic multimodule over the algebras `A`. -/
theorem exists_categoryLine [Limits.HasFiniteBiproducts (C r)]
    (hP : Function.Injective (algebraWall P h r)) (x : LineLabel P E) (hr : ∀ a, x.region a = r)
    (hx : ∀ i, (x.wall i).1 ∈ Set.range (algebraWall P h r)) :
    ∃ y : CategoryLine (regionCat (k := k) r (h r)), HasObject (r := r) x y.multimodule.obj ∧
      ∀ ε, familyAdjacency P E 1 (categoryMap P E h r hP 1 y) ε = familyAdjacency P E 1 x ε := by
  obtain ⟨n, hE, list, M, rfl⟩ := exists_eq_regionLine x r hr
  have hr := mem_insideRegions r n
  obtain ⟨X, ⟨e⟩⟩ := exists_regionFunctor_iso (E := E) (insideRegions_eq r n) hr M.obj
  choose A hA using hx
  obtain ⟨N, ⟨f⟩⟩ := (labelsLine_algebras_iff P E h r (fun i => (A i, (list i).2))
    (fun _ _ hij => hP hij) X).1
      ⟨regionLine hE list M, rfl, ⟨hr, ⟨e⟩⟩, fun i => Prod.ext (hA i).symm rfl⟩
  refine ⟨⟨n, _, N⟩, ⟨hr, ⟨(regionFunctor E _ hr).mapIso f.symm ≪≫ e⟩⟩, fun ε => ?_⟩
  exact congrArg (fun w : Fin n → WallLabel P => show Class (familyLabel θ P E) 2 from
    let S : StratifiedComplex (familyLabel θ P E) 2 :=
      circleSphere (fun i => (w i, (list i).2)) fun _ => r
    if ε = 1 then .mk S.reverse else .mk S) (funext hA)

/-- Inside a region the surfaces are names for the Δ-separable symmetric Frobenius algebras of its
category, and the lines are cyclic multimodules over lists of them, which are the circles around the
lines. -/
theorem exists_regionLabels [Limits.HasFiniteBiproducts (C r)] :
    letI := twistPivotal (θ r) (h r).1
    ∃ A : WallAmong P {r} → SymmetricFrobeniusAlgebra (C r),
      (∀ F : SymmetricFrobeniusAlgebra (C r), ∃ w,
        Nonempty ((⟨(A w).obj⟩ : Mon (C r)) ≅ ⟨F.obj⟩)) ∧
      ∀ x : LineLabel P E, (∀ a, x.region a = r) →
        ∃ (n : ℕ) (list : Fin n → WallAmong P {r} × ℤˣ)
          (M : CyclicMultimodule (regionCat (k := k) r (h r)) (fun w => ⟨(A w).obj⟩) list),
          HasObject (r := r) x M.obj ∧ familyAdjacency P E 1 x (-1) =
            Class.mk (circleSphere (fun i => ((list i).1.1, (list i).2)) fun _ => r) := by
  let _ := twistPivotal (θ r) (h r).1
  obtain ⟨A, ⟨-, h₁⟩, h₂⟩ := exists_wallAlgebras (P := P) (E := E) h r
  refine ⟨A, h₁, fun x hx => ?_⟩
  obtain ⟨n, hE, list, M, rfl⟩ := exists_eq_regionLine x r hx
  have hS : insideRegions r n = {r} := insideRegions_eq r n
  have hr := mem_insideRegions r n
  obtain ⟨X, ⟨e⟩⟩ := exists_regionFunctor_iso (E := E) hS hr M.obj
  let list' (i : Fin n) : WallAmong P {r} × ℤˣ :=
    (⟨(list i).1.1, hS ▸ (list i).1.2⟩, (list i).2)
  obtain ⟨N, ⟨f⟩⟩ := (h₂ list' X).1 ⟨regionLine hE list M, rfl, ⟨hr, ⟨e⟩⟩, fun _ => rfl⟩
  exact ⟨n, list', N, ⟨hr, ⟨(regionFunctor E _ hr).mapIso f.symm ≪≫ e⟩⟩, rfl⟩

end DefectTQFT.RTDefect

end
