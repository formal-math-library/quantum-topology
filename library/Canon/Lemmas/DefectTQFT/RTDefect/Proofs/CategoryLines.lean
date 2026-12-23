import Canon.DefectTQFT.RTDefect.Data.Witnesses.OneCategory
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.RegionProduct
import Canon.Lemmas.DefectTQFT.RTDefect.Constructed.SingleRegion
import Canon.Lemmas.FurtherTheory.RTDefect.MultimoduleIso

/-!
# The labels of one ribbon category

The product of a single region can be taken to be the category of this region.  Then the labels
with the surfaces `A ⊠ 1` alone are those of the category: the Δ-separable symmetric Frobenius
algebras `A` and the cyclic multimodules over lists of them, each exactly once.

## Main definitions

* `DefectTQFT.RTDefect.categoryRegions B hB`: products of copies of `B`, that of one copy being `B`.

## Main results

* `DefectTQFT.RTDefect.bijective_categoryPart`: the comparison of the labels.
-/

open CategoryTheory MonoidalCategory TensorCat Limits FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe u v w t t'

namespace FurtherNotions.RTDefect

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k} {L : Type t} {L' : Type t'}
  {alg : L' → Mon B.Obj} (φ : L → L') {n : ℕ} {list : Fin n → L × ℤˣ}

/-- Under new names of the algebras there are the same multimodules. -/
theorem bijective_rename (hφ : ∀ i j, φ (list i).1 = φ (list j).1 → (list i).1 = (list j).1) :
    Function.Bijective (rename φ hφ : CyclicMultimodule B (fun l => alg (φ l)) list → _) := by
  refine Function.bijective_iff_has_inverse.2 ⟨unname φ, fun M => ?_, fun M => ?_⟩ <;>
  · refine CyclicMultimodule.ext' rfl (heq_of_eq (funext fun i => funext fun a => funext fun h =>
      ?_)) HEq.rfl
    subst h
    rfl

end FurtherNotions.RTDefect

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] (B : LinearRibbonCat.{v + 1, v} k) [HasFiniteBiproducts B.Obj]
  (hB : IsSplitSemisimple k B.Obj)

/-- Products of copies of one category, the product of one copy being the category itself. -/
def categoryRegions : ∀ {n : ℕ} (_ : Fin n → PUnit.{v + 2}),
    RegionProduct k (C := fun _ : Fin n => B.Obj) fun _ => B.twist
  | 1, _ => singleRegionProduct k B.isRibbon.1 hB
  | 0, _ => constructedRegionProduct (fun _ => B.isRibbon.1) fun _ => hB
  | _ + 2, _ => constructedRegionProduct (fun _ => B.isRibbon.1) fun _ => hB

section List

variable (l : List PUnit.{v + 2}) (h : IsRibbon (categoryRegions B hB l.get).twist)
  (a : Fin l.length) {i : PUnit.{v + 2}} (hi : l.get a = i)

/-- The product of a list of copies as a ribbon category. -/
abbrev listRibbon : LinearRibbonCat k where
  Obj := (categoryRegions B hB l.get).carrier
  twist := (categoryRegions B hB l.get).twist
  isRibbon := h

/-- The functor of a factor. -/
abbrev listFunctor : B.Obj ⥤ (listRibbon B hB l h).Obj :=
  factorFunctor (k := k) (C := fun _ => B.Obj) (θ := fun _ => B.twist) (@categoryRegions k _ B _ hB)
    l.get a hi

instance : (listFunctor B hB l h a hi).Braided :=
  factorFunctorBraided (k := k) (C := fun _ => B.Obj) (θ := fun _ => B.twist)
    (@categoryRegions k _ B _ hB) l.get a hi

variable {l}

/-- The functor of the only factor is bijective on multimodules. -/
theorem bijective_map_listFunctor {r : PUnit.{v + 2}} (hl : l = [r]) {L : Type*}
    {alg : L → Mon B.Obj} {alg' : L → Mon (listRibbon B hB l h).Obj} {n : ℕ}
    {list : Fin n → L × ℤˣ} (e : ∀ x, alg' x ≅ (listFunctor B hB l h a hi).mapMon.obj (alg x)) :
    Function.Bijective fun M : CyclicMultimodule B alg list =>
      (M.map (listFunctor B hB l h a hi) (twist_factorFunctor (k := k) (C := fun _ => B.Obj)
        (θ := fun _ => B.twist) (@categoryRegions k _ B _ hB) l.get a hi) fun x => (e x).hom :
          CyclicMultimodule (listRibbon B hB l h) alg' list) := by
  subst hl
  subst hi
  exact CyclicMultimodule.bijective_map_id (Obj := B.Obj) (θ := B.twist) (R := B.rightRigid)
    (h := B.isRibbon) (h' := h) (hθ := fun _ => rfl) (list := list) e

end List

theorem toList_insideRegions (n : ℕ) :
    (insideRegions (PUnit.unit : PUnit.{v + 2}) n).toList = [PUnit.unit] :=
  (congrArg Finset.toList (insideRegions_eq _ _)).trans (Finset.toList_singleton _)

attribute [local instance] categoryPivotal

variable (P : ∀ _ _ : PUnit.{v + 2}, FoldedProduct k B.twist B.twist)
  (hP : Function.Injective (algebraWall (C := fun _ => B.Obj) P (fun _ => B.isRibbon) ⟨⟩))

/-- Different multimodules give different labels. -/
theorem injective_categoryMapLine : Function.Injective (categoryMapLine (C := fun _ => B.Obj)
    (θ := fun _ => B.twist) P (@categoryRegions k _ B _ hB) (fun _ => B.isRibbon) ⟨⟩ hP) := by
  rintro ⟨n, a, M⟩ ⟨m, b, N⟩ e
  obtain rfl : n = m := congrArg LineLabel.size e
  obtain ⟨-, -, hw, hs, hM⟩ := LineLabel.mk.inj e
  obtain rfl : a = b := funext fun i => Prod.ext
    (hP (congrArg (fun w : WallAmong P _ => w.1) (congrFun (eq_of_heq hw) i)))
    (congrFun (eq_of_heq hs) i)
  exact congrArg (CategoryLine.mk n a) ((bijective_map_listFunctor B hB _ _ _
    (toList_insideRegions n) _).1 ((bijective_rename _ _).1 (eq_of_heq hM)))

/-- Every line at walls `A ⊠ 1` is that of a multimodule over the algebras `A`. -/
theorem exists_categoryMapLine_eq (x : LineLabel (C := fun _ => B.Obj) (θ := fun _ => B.twist) P
    (@categoryRegions k _ B _ hB)) (hx : ∀ i, (x.wall i).1 ∈ Set.range
      (algebraWall (C := fun _ => B.Obj) P (fun _ => B.isRibbon) ⟨⟩)) :
    ∃ y, categoryMapLine (C := fun _ => B.Obj) (θ := fun _ => B.twist) P
      (@categoryRegions k _ B _ hB) (fun _ => B.isRibbon) ⟨⟩ hP y = x := by
  obtain ⟨n, hE, list, M, rfl⟩ := exists_eq_regionLine x ⟨⟩ fun _ => rfl
  have hx' (i : Fin n) : (list i).1.1 ∈ Set.range
      (algebraWall (C := fun _ => B.Obj) P (fun _ => B.isRibbon) ⟨⟩) := hx i
  clear hx
  choose A hA using hx'
  have hr := mem_insideRegions (PUnit.unit : PUnit.{v + 2}) n
  let w (A : SymmetricFrobeniusAlgebra B.Obj) : WallAmong P (insideRegions PUnit.unit n) :=
    ⟨algebraWall (C := fun _ => B.Obj) P (fun _ => B.isRibbon) ⟨⟩ A, hr, hr⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ℤˣ, s = fun i => (list i).2 := ⟨_, rfl⟩
  have h : list = fun i => (w (A i), s i) :=
    funext fun i => Prod.ext (Subtype.ext (hA i).symm) (congrFun hs i).symm
  clear hs hA
  subst h
  obtain ⟨M, rfl⟩ := (bijective_rename (list := fun i => (A i, s i)) w
    fun _ _ h => hP (congrArg Subtype.val h)).2 M
  let _ : (regionFunctor (k := k) (C := fun _ => B.Obj) (θ := fun _ => B.twist)
    (@categoryRegions k _ B _ hB) _ hr).Braided := factorFunctorBraided (k := k)
      (C := fun _ => B.Obj) (θ := fun _ => B.twist) (@categoryRegions k _ B _ hB) _ _ _
  obtain ⟨N, hN⟩ := (bijective_map_listFunctor B hB hE _ _ (toList_insideRegions n)
    (alg := fun A : SymmetricFrobeniusAlgebra B.Obj => ⟨A.obj⟩) fun A =>
      pairOneIso _ _ (P ⟨⟩ ⟨⟩) _ (wallFunctorIso (C := fun _ => B.Obj) (θ := fun _ => B.twist) P
        (@categoryRegions k _ B _ hB) _ hr hr) (isMonoidal_wallFunctorIso (C := fun _ => B.Obj)
          (θ := fun _ => B.twist) P (@categoryRegions k _ B _ hB) _ hr hr) ⟨A.obj⟩).2 M
  exact ⟨⟨n, fun i => (A i, s i), N⟩, congrArg (fun M => regionLine hE _ (rename w _ M)) hN⟩

/-- The labels of regions, surfaces and lines of one category are all labels with the walls `A ⊠ 1`
alone, each exactly once. -/
theorem bijective_categoryPart : ∀ i : Fin 4, i ≠ 0 → Function.Bijective
    (categoryPart (C := fun _ => B.Obj) (θ := fun _ => B.twist) P (@categoryRegions k _ B _ hB)
      (fun _ => B.isRibbon) ⟨⟩ hP i)
  | 0, h => absurd rfl h
  | 1, _ => ⟨fun _ _ e => injective_categoryMapLine B hB P hP (congrArg Subtype.val e),
      fun ⟨x, hx⟩ => (exists_categoryMapLine_eq B hB P hP x hx).imp fun _ h => Subtype.ext h⟩
  | 2, _ => ⟨fun _ _ e => hP (congrArg Subtype.val e), fun ⟨_, A, hA⟩ => ⟨A, Subtype.ext hA⟩⟩
  | 3, _ => ⟨fun _ _ _ => rfl, fun _ => ⟨⟨⟩, rfl⟩⟩

end DefectTQFT.RTDefect

end
