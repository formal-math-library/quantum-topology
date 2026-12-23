/-
Squares of closed morphisms of a differential graded symmetric monoidal category.
-/
import Canon.CategoryTheory.Linear.QuasiIsomorphism
import Canon.ChainFactorization.DGModule
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms

/-!
# Squares of closed morphisms

The closed morphisms `i : U ⟶ V` of degree `0` of a differential graded symmetric monoidal category
are the objects of another one, whose morphisms are the commuting squares.

## Main definitions

* `CategoryTheory.ClosedArrow`: the closed morphisms of degree `0` with the commuting squares.
-/

universe w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory DGSymmetricMonoidalCategory ChainFactorization

/-- The closed morphisms of degree `0` of a differential graded category, as the objects of the
category of commuting squares. -/
structure ClosedArrow (R : Type w) [CommRing R] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear R C] [ChainDGCategory R C] where
  /-- The source. -/
  source : C
  /-- The target. -/
  target : C
  /-- The morphism. -/
  hom : source ⟶ target
  hom_mem : closedDegZero C hom

namespace ClosedArrow

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

/-- The commuting squares between two closed morphisms. -/
def squares (i j : ClosedArrow R C) :
    Submodule R ((i.source ⟶ j.source) × (i.target ⟶ j.target)) :=
  LinearMap.eqLocus (Linear.rightComp R i.source j.hom ∘ₗ LinearMap.fst R _ _)
    (Linear.leftComp R j.target i.hom ∘ₗ LinearMap.snd R _ _)

instance : Category (ClosedArrow R C) where
  Hom i j := squares i j
  id i := ⟨(𝟙 _, 𝟙 _), (Category.id_comp _).trans (Category.comp_id _).symm⟩
  comp {i j k} f g := ⟨(f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2), by
    have hf : f.1.1 ≫ j.hom = i.hom ≫ f.1.2 := f.2
    have hg : g.1.1 ≫ k.hom = j.hom ≫ g.1.2 := g.2
    show (f.1.1 ≫ g.1.1) ≫ k.hom = i.hom ≫ f.1.2 ≫ g.1.2
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]⟩
  id_comp _ := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id _ := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc _ _ _ := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

instance : Preadditive (ClosedArrow R C) where
  homGroup i j := inferInstanceAs (AddCommGroup (squares i j))
  add_comp _ _ _ _ _ _ := Subtype.ext (Prod.ext (Preadditive.add_comp _ _ _ _ _ _)
    (Preadditive.add_comp _ _ _ _ _ _))
  comp_add _ _ _ _ _ _ := Subtype.ext (Prod.ext (Preadditive.comp_add _ _ _ _ _ _)
    (Preadditive.comp_add _ _ _ _ _ _))

instance : Linear R (ClosedArrow R C) where
  homModule i j := inferInstanceAs (Module R (squares i j))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Prod.ext (Linear.smul_comp _ _ _ _ _ _)
    (Linear.smul_comp _ _ _ _ _ _))
  comp_smul _ _ _ _ _ _ := Subtype.ext (Prod.ext (Linear.comp_smul _ _ _ _ _ _)
    (Linear.comp_smul _ _ _ _ _ _))

/-- The side of a square between the sources. -/
def left (i j : ClosedArrow R C) : (i ⟶ j) →ₗ[R] (i.source ⟶ j.source) :=
  LinearMap.fst R _ _ ∘ₗ (squares i j).subtype

/-- The side of a square between the targets. -/
def right (i j : ClosedArrow R C) : (i ⟶ j) →ₗ[R] (i.target ⟶ j.target) :=
  LinearMap.snd R _ _ ∘ₗ (squares i j).subtype

variable {i j k : ClosedArrow R C}

theorem hom_ext {f g : i ⟶ j} (h₁ : left i j f = left i j g) (h₂ : right i j f = right i j g) :
    f = g :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem w (f : i ⟶ j) : left i j f ≫ j.hom = i.hom ≫ right i j f := f.2

/-- The square with given sides. -/
def mk' (f : i.source ⟶ j.source) (g : i.target ⟶ j.target) (h : f ≫ j.hom = i.hom ≫ g) : i ⟶ j :=
  ⟨(f, g), h⟩

/-- The squares whose sides have degree `n`. -/
def degree (i j : ClosedArrow R C) (n : ℤ) : Submodule R (i ⟶ j) :=
  (homDeg i.source j.source n).comap (left i j) ⊓ (homDeg i.target j.target n).comap (right i j)

variable (i j) in
theorem isInternal_degree : DirectSum.IsInternal (degree i j) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · have key {X Y : C} (F : (i ⟶ j) →ₗ[R] (X ⟶ Y)) (hF : ∀ n, degree i j n ≤ (homDeg X Y n).comap F)
        {n : ℤ} {x : i ⟶ j} (hx : x ∈ degree i j n) (hx' : x ∈ ⨆ m ≠ n, degree i j m) : F x = 0 :=
      Submodule.disjoint_def.1 (iSupIndep_def.1
        (DirectSum.Decomposition.isInternal (homDeg (R := R) X Y)).submodule_iSupIndep n) _
          (hF n hx) ((iSup₂_le fun m hm x hx => Submodule.mem_iSup_of_mem m
            (Submodule.mem_iSup_of_mem hm (hF m hx)) :
              ⨆ m ≠ n, degree i j m ≤ (⨆ m ≠ n, homDeg X Y m).comap F) hx')
    exact iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun x hx hx' =>
      hom_ext ((key _ (fun _ => inf_le_left) hx hx').trans (map_zero _).symm)
        ((key _ (fun _ => inf_le_right) hx hx').trans (map_zero _).symm)
  · classical
    refine eq_top_iff.2 fun x _ => ?_
    let p := DirectSum.decompose (homDeg i.source j.source) (left i j x)
    let q := DirectSum.decompose (homDeg i.target j.target) (right i j x)
    have h (n : ℤ) : (p n : i.source ⟶ j.source) ≫ j.hom = i.hom ≫ (q n : i.target ⟶ j.target) := by
      have h₁ := decompose_map (ℳ := homDeg i.source j.source) (𝒩 := homDeg i.source j.target)
        (Linear.rightComp R i.source j.hom)
        (fun hx => comp_mem_of_right hx j.hom_mem.1) (left i j x) n
      have h₂ := decompose_map (ℳ := homDeg i.target j.target) (𝒩 := homDeg i.source j.target)
        (Linear.leftComp R j.target i.hom)
        (fun hx => comp_mem_of_left i.hom_mem.1 hx) (right i j x) n
      exact h₁.trans ((congrArg (fun y => (DirectSum.decompose (homDeg i.source j.target) y n :
        i.source ⟶ j.target)) (w x)).trans h₂.symm)
    have hx : x = ∑ n ∈ p.support ∪ q.support, mk' (p n : i.source ⟶ j.source) (q n) (h n) := by
      refine hom_ext ?_ ?_
      · rw [map_sum]
        refine (DirectSum.sum_support_decompose (homDeg i.source j.source) (left i j x)).symm.trans
          (Finset.sum_subset Finset.subset_union_left fun n _ hn => ?_)
        rw [DFinsupp.notMem_support_iff] at hn
        exact congrArg Subtype.val hn
      · rw [map_sum]
        refine (DirectSum.sum_support_decompose (homDeg i.target j.target) (right i j x)).symm.trans
          (Finset.sum_subset Finset.subset_union_right fun n _ hn => ?_)
        rw [DFinsupp.notMem_support_iff] at hn
        exact congrArg Subtype.val hn
    rw [hx]
    exact Submodule.sum_mem _ fun n _ => Submodule.mem_iSup_of_mem n ⟨(p n).2, (q n).2⟩

instance : ChainDGCategory R (ClosedArrow R C) where
  homDeg := degree
  decomposition i j := (isInternal_degree i j).chooseDecomposition
  d i j := ((d i.source j.source ∘ₗ left i j).prod (d i.target j.target ∘ₗ right i j)).codRestrict
    (squares i j) fun f => (d_comp_of_right _ j.hom_mem).symm.trans
      ((congrArg (d i.source j.target) (w f)).trans (d_comp_of_left i.hom_mem _))
  d_mem hf := ⟨d_mem hf.1, d_mem hf.2⟩
  d_d f := hom_ext (d_d (left _ _ f)) (d_d (right _ _ f))
  id_mem i := ⟨id_mem i.source, id_mem i.target⟩
  comp_mem hf hg := ⟨comp_mem hf.1 hg.1, comp_mem hf.2 hg.2⟩
  d_comp f _ hg := hom_ext (d_comp (left _ _ f) hg.1) (d_comp (right _ _ f) hg.2)

section Homology

/-- Composition with the source of a square is onto on the morphisms to the target `V'` of another
one. -/
def Extends (i j : ClosedArrow R C) : Prop :=
  ∀ f : i.source ⟶ j.target, ∃ g : i.target ⟶ j.target, i.hom ≫ g = f

theorem isHomologyIso_left (hs : Extends i j)
    (hi : IsHomologyIso (d i.target j.target) (d i.source j.target)
      (Linear.leftComp R j.target i.hom)) :
    IsHomologyIso (d i j) (d i.source j.source) (left i j) := by
  refine ⟨rfl, fun x hx => ?_, fun z hz => ?_⟩
  · rintro ⟨u, hu⟩
    have h₁ : d _ _ (right i j x) = 0 := congrArg (right i j) hx
    obtain ⟨v, hv⟩ := hs (u ≫ j.hom)
    have h₂ : i.hom ≫ (right i j x - d _ _ v) = 0 := by
      rw [Preadditive.comp_sub, ← w, ← hu, ← d_comp_of_left i.hom_mem, hv,
        d_comp_of_right _ j.hom_mem, sub_self]
    obtain ⟨e, he⟩ := hi.2.1 (right i j x - d _ _ v) (by rw [map_sub, h₁, d_d, sub_self])
      (by rw [Linear.leftComp_apply, h₂]; exact zero_mem _)
    obtain ⟨z, hz, y, hy⟩ := hi.2.2 (i.hom ≫ e) (by rw [d_comp_of_left i.hom_mem, he, h₂])
    obtain ⟨y, rfl⟩ := hs y
    refine ⟨mk' u (v + (e - z - d _ _ y)) ?_, hom_ext hu ?_⟩
    · rw [Linear.leftComp_apply] at hy
      rw [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.comp_sub,
        ← d_comp_of_left i.hom_mem y, hy, sub_self, add_zero, hv]
    · show d _ _ (v + (e - z - d _ _ y)) = _
      rw [map_add, map_sub, map_sub, hz, d_d, he]
      abel
  · obtain ⟨g, hg, y, hy⟩ := hi.2.2 (z ≫ j.hom) (by
      rw [d_comp_of_right _ j.hom_mem, hz, Limits.zero_comp])
    obtain ⟨y, rfl⟩ := hs y
    refine ⟨mk' z (g + d _ _ y) ?_, hom_ext hz ?_, ?_⟩
    · rw [Preadditive.comp_add, ← d_comp_of_left i.hom_mem, hy, Linear.leftComp_apply]
      abel
    · show d _ _ (g + d _ _ y) = 0
      rw [map_add, hg, d_d, add_zero]
    · exact ⟨0, (map_zero _).trans (sub_self z).symm⟩

theorem isHomologyIso_right (hs : Extends i j)
    (hj : IsHomologyIso (d i.source j.source) (d i.source j.target)
      (Linear.rightComp R i.source j.hom)) :
    IsHomologyIso (d i j) (d i.target j.target) (right i j) := by
  refine ⟨rfl, fun x hx => ?_, fun z hz => ?_⟩
  · rintro ⟨v, hv⟩
    have h₁ : d _ _ (left i j x) = 0 := congrArg (left i j) hx
    have h₂ : left i j x ≫ j.hom = d _ _ (i.hom ≫ v) := by
      rw [w, ← hv, d_comp_of_left i.hom_mem]
    obtain ⟨u, hu⟩ := hj.2.1 (left i j x) h₁ ⟨_, h₂.symm⟩
    obtain ⟨z, hz, y, hy⟩ := hj.2.2 (u ≫ j.hom - i.hom ≫ v) (by
      rw [map_sub, d_comp_of_right _ j.hom_mem, hu, h₂, sub_self])
    obtain ⟨y, rfl⟩ := hs y
    refine ⟨mk' (u - z) (v + d _ _ y) ?_, hom_ext ?_ ?_⟩
    · rw [Preadditive.sub_comp, Preadditive.comp_add, ← d_comp_of_left i.hom_mem, hy,
        Linear.rightComp_apply]
      abel
    · show d _ _ (u - z) = _
      rw [map_sub, hz, sub_zero, hu]
    · show d _ _ (v + d _ _ y) = _
      rw [map_add, d_d, add_zero, hv]
  · obtain ⟨f, hf, y, hy⟩ := hj.2.2 (i.hom ≫ z) (by
      rw [d_comp_of_left i.hom_mem, hz, Limits.comp_zero])
    obtain ⟨y, rfl⟩ := hs y
    refine ⟨mk' f (z - d _ _ y) ?_, hom_ext hf ?_, ?_⟩
    · rw [Preadditive.comp_sub, ← d_comp_of_left i.hom_mem, hy, Linear.rightComp_apply]
      abel
    · show d _ _ (z - d _ _ y) = 0
      rw [map_sub, hz, d_d, sub_zero]
    · exact ⟨y, (sub_sub_cancel z (d _ _ y)).symm⟩

end Homology

/-- The isomorphism given by isomorphisms of the sources and of the targets. -/
def isoMk (e : i.source ≅ j.source) (e' : i.target ≅ j.target)
    (h : e.hom ≫ j.hom = i.hom ≫ e'.hom) : i ≅ j where
  hom := mk' e.hom e'.hom h
  inv := mk' e.inv e'.inv (by rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc,
    e'.hom_inv_id, Category.comp_id])
  hom_inv_id := hom_ext e.hom_inv_id e'.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id e'.inv_hom_id

section Monoidal

variable [DGSymmetricMonoidalCategory R C]

/-- The union of two closed morphisms. -/
@[simps]
def union (i j : ClosedArrow R C) : ClosedArrow R C where
  source := tensorObj i.source j.source
  target := tensorObj i.target j.target
  hom := tensorHom i.hom j.hom
  hom_mem := closedDegZero_tensorHom i.hom_mem j.hom_mem

instance : DGSymmetricMonoidalCategory R (ClosedArrow R C) where
  tensorObj := union
  tensorHom {i i' j j'} := LinearMap.mk₂ R
    (fun f g => mk' (i := union i j) (j := union i' j') (tensorHom (left i i' f) (left j j' g))
      (tensorHom (right i i' f) (right j j' g)) (by
        dsimp only [union]
        rw [tensorHom_comp_of_right _ _ _ j'.hom_mem.1, w, w,
          tensorHom_comp_of_left _ _ _ i.hom_mem.1]))
    (fun f f' g => hom_ext (LinearMap.map_add₂ tensorHom _ _ _)
      (LinearMap.map_add₂ tensorHom _ _ _))
    (fun r f g => hom_ext (LinearMap.map_smul₂ tensorHom _ _ _)
      (LinearMap.map_smul₂ tensorHom _ _ _))
    (fun f g g' => hom_ext (map_add (tensorHom _) _ _) (map_add (tensorHom _) _ _))
    (fun r f g => hom_ext (map_smul (tensorHom _) _ _) (map_smul (tensorHom _) _ _))
  tensorHom_mem hf hg := ⟨tensorHom_mem hf.1 hg.1, tensorHom_mem hf.2 hg.2⟩
  d_tensorHom g hf := hom_ext (d_tensorHom _ hf.1) (d_tensorHom _ hf.2)
  tensorHom_id i j := hom_ext (tensorHom_id _ _) (tensorHom_id _ _)
  tensorHom_comp _ _ _ hf hg' := hom_ext (tensorHom_comp _ _ hf.1 hg'.1)
    (tensorHom_comp _ _ hf.2 hg'.2)
  associator i j k := isoMk (associator _ _ _) (associator _ _ _) (associator_naturality _ _ _).symm
  associator_mem i j k := ⟨⟨(associator_mem _ _ _).1, (associator_mem _ _ _).1⟩,
    hom_ext (associator_mem _ _ _).2 (associator_mem _ _ _).2⟩
  associator_naturality f g h := hom_ext (associator_naturality _ _ _) (associator_naturality _ _ _)
  braiding i j := isoMk (braiding _ _) (braiding _ _)
    (tensorHom_comp_braiding i.hom_mem j.hom_mem).symm
  braiding_mem i j := ⟨⟨(braiding_mem _ _).1, (braiding_mem _ _).1⟩,
    hom_ext (braiding_mem _ _).2 (braiding_mem _ _).2⟩
  braiding_naturality hf hg := hom_ext (braiding_naturality hf.1 hg.1)
    (braiding_naturality hf.2 hg.2)
  pentagon _ _ _ _ := hom_ext (pentagon _ _ _ _) (pentagon _ _ _ _)
  hexagon _ _ _ := hom_ext (hexagon _ _ _) (hexagon _ _ _)
  symmetry _ _ := hom_ext (symmetry _ _) (symmetry _ _)

variable (R C) in
/-- The source, as a monoidal functor with identity comparison maps. -/
@[simps obj μ]
def sourceFunctor : DGSymmetricMonoidalFunctor R (ClosedArrow R C) C where
  obj i := i.source
  map f := left _ _ f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := hf.1
  map_d _ := rfl
  μ _ _ := 𝟙 _
  μ_mem _ _ := (closedDegZero C).id_mem _
  μ_natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity i j k := id_associativity i.source j.source k.source
  symmetry _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

variable (R C) in
/-- The target, as a monoidal functor with identity comparison maps. -/
@[simps obj μ]
def targetFunctor : DGSymmetricMonoidalFunctor R (ClosedArrow R C) C where
  obj i := i.target
  map f := right _ _ f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_mem hf := hf.2
  map_d _ := rfl
  μ _ _ := 𝟙 _
  μ_mem _ _ := (closedDegZero C).id_mem _
  μ_natural _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity i j k := id_associativity i.target j.target k.target
  symmetry _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

instance isIso_μ_sourceFunctor (i j : ClosedArrow R C) : IsIso ((sourceFunctor R C).μ i j) :=
  inferInstanceAs (IsIso (𝟙 (tensorObj i.source j.source)))

instance isIso_μ_targetFunctor (i j : ClosedArrow R C) : IsIso ((targetFunctor R C).μ i j) :=
  inferInstanceAs (IsIso (𝟙 (tensorObj i.target j.target)))

end Monoidal

end ClosedArrow

end CategoryTheory

end
