import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.SimplexValues

/-!
# Mixed maps as sections over their base

For a map of simplicial spaces and a subcomplex of a simplicial set `K`, the families parametrised
by a simplicial set of a simplex of `K` with a value in the target and compatible lifts on its
faces in the subcomplex form a simplicial set over `K`. Its sections over a subcomplex of a
simplicial set over `K` are the mixed maps.

## Main definitions

* `HigherFusion.MixedSimplex`, `HigherFusion.mixedSimplices`
* `HigherFusion.mixedSection`: the section of a mixed map.

## Main results

* `HigherFusion.mixedSection_injective`, `HigherFusion.exists_mixedSection`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory Simplicial Opposite Limits
open SSet.Subcomplex (homOfLE)

namespace HigherFusion

variable {C₀ C₁ : SimplicialSpace.{0}} (F : C₀ ⟶ C₁) {K : SSet.{0}} (L : K.Subcomplex)
  (V : SSet.{0})

/-- A simplex of the base with a value in the target and lifts on its faces in the subcomplex. -/
structure MixedSimplex (n : SimplexCategoryᵒᵖ) : Type where
  /-- The simplex of the base. -/
  base : K.obj n
  /-- The value. -/
  main : V ⟶ C₁.obj n
  /-- The lifts. -/
  part : ∀ {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m), K.map θ base ∈ L.obj m → (V ⟶ C₀.obj m)
  part_map : ∀ {m m' : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (θ' : m ⟶ m') (h : K.map θ base ∈ L.obj m)
    (h' : K.map (θ ≫ θ') base ∈ L.obj m'), part (θ ≫ θ') h' = part θ h ≫ C₀.map θ'
  part_comp : ∀ {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (h : K.map θ base ∈ L.obj m),
    part θ h ≫ F.app m = main ≫ C₁.map θ

variable {F L V} {n n' : SimplexCategoryᵒᵖ}

theorem MixedSimplex.ext' {x y : MixedSimplex F L V n} (h₁ : x.base = y.base)
    (h₂ : x.main = y.main)
    (h₃ : ∀ (m : SimplexCategoryᵒᵖ) (θ : n ⟶ m) (h : K.map θ x.base ∈ L.obj m)
      (h' : K.map θ y.base ∈ L.obj m), x.part θ h = y.part θ h') : x = y := by
  obtain ⟨b, a, p, _, _⟩ := x
  obtain ⟨b', a', p', _, _⟩ := y
  obtain rfl : b = b' := h₁
  obtain rfl : a = a' := h₂
  obtain rfl : @p = @p' := funext fun m ↦ funext fun θ ↦ funext fun h ↦ h₃ m θ h h
  rfl

theorem MixedSimplex.part_congr (x : MixedSimplex F L V n) {m : SimplexCategoryᵒᵖ}
    {θ θ' : n ⟶ m} (e : θ = θ') (h : K.map θ x.base ∈ L.obj m) :
    x.part θ h = x.part θ' (e ▸ h) := by
  subst e
  rfl

theorem MixedSimplex.part_eq_of_eq {x y : MixedSimplex F L V n} (e : x = y) {m : SimplexCategoryᵒᵖ}
    (θ : n ⟶ m) (h : K.map θ x.base ∈ L.obj m) (h' : K.map θ y.base ∈ L.obj m) :
    x.part θ h = y.part θ h' := by
  subst e
  rfl

/-- The restriction of a mixed simplex along an operator. -/
def MixedSimplex.restrict (x : MixedSimplex F L V n) (θ : n ⟶ n') : MixedSimplex F L V n' where
  base := K.map θ x.base
  main := x.main ≫ C₁.map θ
  part θ' h := x.part (θ ≫ θ') (by rwa [Functor.map_comp_apply])
  part_map θ₁ θ₂ h h' := (x.part_congr (Category.assoc _ _ _).symm _).trans (x.part_map _ _ _ _)
  part_comp θ' h := by rw [x.part_comp, Category.assoc, Functor.map_comp]

variable (F L V) in
/-- The simplicial set of mixed simplices. -/
def mixedSimplices : SSet.{0} where
  obj := MixedSimplex F L V
  map θ := ↾fun x ↦ x.restrict θ
  map_id n := ConcreteCategory.hom_ext _ _ fun x ↦ MixedSimplex.ext'
    (ConcreteCategory.congr_hom (K.map_id n) x.base)
    (by simp [MixedSimplex.restrict]) fun m θ h h' ↦ x.part_congr (Category.id_comp θ) _
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x ↦ MixedSimplex.ext'
    (ConcreteCategory.congr_hom (K.map_comp θ θ') x.base)
    (by simp [MixedSimplex.restrict]) fun m θ'' h h' ↦ x.part_congr (Category.assoc θ θ' θ'') _

variable (F L V) in
/-- The projection to the base. -/
def mixedBase : mixedSimplices F L V ⟶ K where
  app _ := ↾MixedSimplex.base
  naturality _ _ _ := rfl

/-- Restriction of the parameters. -/
def mixedSimplicesMap {W : SSet.{0}} (i : W ⟶ V) :
    mixedSimplices F L V ⟶ mixedSimplices F L W where
  app n := ↾fun x : MixedSimplex F L V n ↦
    (({ base := x.base
        main := i ≫ x.main
        part := fun θ h ↦ i ≫ x.part θ h
        part_map := fun θ θ' h h' ↦ by rw [x.part_map θ θ' h h', Category.assoc]
        part_comp := fun θ h ↦ by rw [Category.assoc, x.part_comp, Category.assoc] } :
      MixedSimplex F L W n))
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun x ↦
    MixedSimplex.ext' rfl (Category.assoc _ _ _).symm fun _ _ _ _ ↦ rfl

@[simp]
theorem mixedSimplicesMap_base {W : SSet.{0}} (i : W ⟶ V) :
    mixedSimplicesMap i ≫ mixedBase F L W = mixedBase F L V :=
  rfl

variable {K' : SSet.{0}} {g : K' ⟶ K} {A B : K'.Subcomplex}

/-- A face in the subcomplex of a simplex of a subcomplex lies in their intersection. -/
theorem map_mem_preimage_inf {n m : SimplexCategoryᵒᵖ} (x : (A : SSet.{0}).obj n) (θ : n ⟶ m)
    (h : K.map θ (g.app n x.1) ∈ L.obj m) :
    K'.map θ x.1 ∈ (L.preimage g ⊓ A).obj m := by
  refine ⟨?_, A.map θ x.2⟩
  change g.app m (K'.map θ x.1) ∈ L.obj m
  rwa [NatTrans.naturality_apply]

/-- The mixed simplices of a mixed map at the simplices of its source. -/
noncomputable def mixedSection (ψ : V ⟶ mixedMaps F (L.preimage g) A) :
    (A : SSet.{0}) ⟶ mixedSimplices F L V where
  app n := ↾fun x ↦
    { base := g.app n x.1
      main := valueAt (ψ ≫ pullback.snd _ _) x
      part := fun θ h ↦ valueAt (ψ ≫ pullback.fst _ _) ⟨_, map_mem_preimage_inf x θ h⟩
      part_map := fun θ θ' _ _ ↦ Eq.trans
        (congrArg (valueAt (ψ ≫ pullback.fst _ _))
          (Subtype.ext (ConcreteCategory.congr_hom (K'.map_comp θ θ') x.1)))
        (valueAt_map _ θ' _)
      part_comp := fun θ _ ↦ Eq.trans
        ((valueAt_postcomp (ψ ≫ pullback.fst _ _) F _).symm.trans
          ((congrArg (fun t ↦ valueAt t _) ((Category.assoc ψ _ _).trans
            ((congrArg (ψ ≫ ·) pullback.condition).trans (Category.assoc ψ _ _).symm))).trans
              (valueAt_precomp _ _ _)))
        (valueAt_map (ψ ≫ pullback.snd _ _) θ x) }
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x ↦ MixedSimplex.ext'
    (NatTrans.naturality_apply g θ x.1) (valueAt_map (ψ ≫ pullback.snd _ _) θ x)
    fun _ θ' _ _ ↦ congrArg (valueAt (ψ ≫ pullback.fst _ _))
      (Subtype.ext (ConcreteCategory.congr_hom (K'.map_comp θ θ') x.1).symm)

@[simp]
theorem mixedSection_base (ψ : V ⟶ mixedMaps F (L.preimage g) A) :
    mixedSection ψ ≫ mixedBase F L V = A.ι ≫ g :=
  rfl

/-- A simplex in the left part as one of the subcomplex. -/
abbrev infToRight {n : SimplexCategoryᵒᵖ}
    (x : ((L.preimage g ⊓ A : K'.Subcomplex) : SSet.{0}).obj n) : (A : SSet.{0}).obj n :=
  ⟨x.1, x.2.2⟩

theorem map_id_mem {n : SimplexCategoryᵒᵖ}
    (x : ((L.preimage g ⊓ A : K'.Subcomplex) : SSet.{0}).obj n) :
    K.map (𝟙 n) (g.app n x.1) ∈ L.obj n := by
  have h : g.app n x.1 ∈ L.obj n := x.2.1
  exact (ConcreteCategory.congr_hom (K.map_id n) (g.app n x.1)).symm ▸ h

/-- The lift at a simplex of the left part is the part at the identity. -/
theorem mixedSection_part_id (ψ : V ⟶ mixedMaps F (L.preimage g) A) {n : SimplexCategoryᵒᵖ}
    (x : ((L.preimage g ⊓ A : K'.Subcomplex) : SSet.{0}).obj n) :
    ((mixedSection ψ).app n (infToRight x)).part (𝟙 n) (map_id_mem x) =
      valueAt (ψ ≫ pullback.fst _ _) x :=
  congrArg (valueAt (ψ ≫ pullback.fst _ _))
    (Subtype.ext (ConcreteCategory.congr_hom (K'.map_id n) x.1))

/-- Mixed maps with equal mixed simplices are equal. -/
theorem mixedSection_injective :
    Function.Injective (mixedSection : (V ⟶ mixedMaps F (L.preimage g) A) → _) := fun ψ ψ' h ↦ by
  refine pullback.hom_ext (valueEquiv.injective ?_) (valueEquiv.injective ?_)
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    have e : (mixedSection ψ).app n (infToRight x) = (mixedSection ψ').app n (infToRight x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h n) (infToRight x)
    have e' := MixedSimplex.part_eq_of_eq e (𝟙 n) (map_id_mem x) (map_id_mem x)
    exact (mixedSection_part_id ψ x).symm.trans (e'.trans (mixedSection_part_id ψ' x))
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    have e : (mixedSection ψ).app n x = (mixedSection ψ').app n x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app h n) x
    have e' : ((mixedSection ψ).app n x).main = ((mixedSection ψ').app n x).main :=
      congrArg (fun y : MixedSimplex F L V n ↦ y.main) e
    exact e'

/-- Every section over a subcomplex is the section of a mixed map. -/
theorem exists_mixedSection (s : (A : SSet.{0}) ⟶ mixedSimplices F L V)
    (hs : s ≫ mixedBase F L V = A.ι ≫ g) :
    ∃ ψ : V ⟶ mixedMaps F (L.preimage g) A, mixedSection ψ = s := by
  have hb : ∀ (n : SimplexCategoryᵒᵖ) (x : (A : SSet.{0}).obj n),
      (s.app n x).base = g.app n x.1 := fun n x ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app hs n) x :)
  have hL : ∀ {n : SimplexCategoryᵒᵖ}
      (x : ((L.preimage g ⊓ A : K'.Subcomplex) : SSet.{0}).obj n),
      K.map (𝟙 n) (s.app n (infToRight x)).base ∈ L.obj n := fun x ↦ by
    have h := map_id_mem x
    have e := hb _ (infToRight x)
    exact Eq.mpr (congrArg (fun y ↦ K.map (𝟙 _) y ∈ L.obj _) e) h
  let φ₁ : (A : SSet.{0}) ⟶ levelMaps V C₁ :=
    { app := fun n ↦ ↾fun x ↦ (s.app n x).main
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        congrArg MixedSimplex.main (NatTrans.naturality_apply s θ x) }
  let φ₀ : ((L.preimage g ⊓ A : K'.Subcomplex) : SSet.{0}) ⟶ levelMaps V C₀ :=
    { app := fun n ↦ ↾fun x ↦ (s.app n (infToRight x)).part (𝟙 n) (hL x)
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        have e : s.app m (infToRight (((L.preimage g ⊓ A : K'.Subcomplex) : SSet.{0}).map θ x)) =
            (s.app n (infToRight x)).restrict θ :=
          NatTrans.naturality_apply s θ (infToRight x)
        have hθ : K.map (𝟙 m) ((s.app n (infToRight x)).restrict θ).base ∈ L.obj m :=
          e ▸ hL _
        refine (MixedSimplex.part_eq_of_eq e (𝟙 m) (hL _) hθ).trans ?_
        have hθ' : K.map (𝟙 n ≫ θ) (s.app n (infToRight x)).base ∈ L.obj m := by
          rw [Category.id_comp, ← Category.comp_id θ, Functor.map_comp_apply]
          exact hθ
        exact ((s.app n (infToRight x)).part_congr
          (show θ ≫ 𝟙 m = 𝟙 n ≫ θ by simp) _).trans
            ((s.app n (infToRight x)).part_map (𝟙 n) θ (hL x) hθ') }
  have h₀ : ∀ (n : SimplexCategoryᵒᵖ) x, valueAt (valueEquiv.symm φ₀) x = φ₀.app n x :=
    fun _ x ↦ valueAt_valueEquiv_symm φ₀ x
  have h₁ : ∀ (n : SimplexCategoryᵒᵖ) x, valueAt (valueEquiv.symm φ₁) x = φ₁.app n x :=
    fun _ x ↦ valueAt_valueEquiv_symm φ₁ x
  refine ⟨pullback.lift (valueEquiv.symm φ₀) (valueEquiv.symm φ₁) (valueEquiv.injective ?_), ?_⟩
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine (valueAt_postcomp _ F x).trans (Eq.trans ?_ (valueAt_precomp _ _ x).symm)
    refine ((congrArg (· ≫ F.app n) (h₀ n x)).trans
      ((s.app n (infToRight x)).part_comp (𝟙 n) (hL x))).trans ?_
    rw [C₁.map_id, Category.comp_id]
    exact (h₁ n (infToRight x)).symm
  · refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    refine MixedSimplex.ext' (hb n x).symm ?_ fun m θ h h' ↦ ?_
    · exact (congrArg (fun t ↦ valueAt t x) (pullback.lift_snd _ _ _)).trans (h₁ n x)
    · have e : s.app m (infToRight (A := A) ⟨_, map_mem_preimage_inf x θ h⟩) =
          (s.app n x).restrict θ :=
        NatTrans.naturality_apply s θ x
      refine (congrArg (fun t ↦ valueAt t _) (pullback.lift_fst _ _ _)).trans
        ((h₀ m ⟨_, map_mem_preimage_inf x θ h⟩).trans ?_)
      exact (MixedSimplex.part_eq_of_eq e (𝟙 m) (hL _) (e ▸ hL _)).trans
        ((s.app n x).part_congr (Category.comp_id θ) _)

/-- Sections of restricted mixed maps are restricted sections. -/
theorem mixedSection_restrict (ψ : V ⟶ mixedMaps F (L.preimage g) B) (h : A ≤ B) :
    mixedSection (ψ ≫ mixedRestrict F (L.preimage g) h) =
      SSet.Subcomplex.homOfLE h ≫ mixedSection ψ := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    MixedSimplex.ext' (show g.app n x.1 = _ from rfl) ?_ fun _ θ _ _ ↦ ?_)
  · refine (congrArg (fun t ↦ valueAt t x) ((Category.assoc _ _ _).trans
      ((congrArg (ψ ≫ ·) (mixedRestrict_snd F (L.preimage g) h)).trans
        (Category.assoc _ _ _).symm))).trans (valueAt_precomp _ _ _)
  · refine (congrArg (fun t ↦ valueAt t _) ((Category.assoc _ _ _).trans
      ((congrArg (ψ ≫ ·) (mixedRestrict_fst F (L.preimage g) h)).trans
        (Category.assoc _ _ _).symm))).trans (valueAt_precomp _ _ _)

/-- Sections are natural in the parameters. -/
theorem mixedSection_comp {W : SSet.{0}} (i : W ⟶ V)
    (ψ : V ⟶ mixedMaps F (L.preimage g) A) :
    mixedSection (i ≫ ψ) = mixedSection ψ ≫ mixedSimplicesMap i := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    MixedSimplex.ext' (show g.app n x.1 = _ from rfl) ?_ fun _ θ _ _ ↦ ?_)
  · exact (congrArg (fun t ↦ valueAt t x) (Category.assoc _ _ _)).trans (valueAt_comp _ _ _)
  · exact (congrArg (fun t ↦ valueAt t _) (Category.assoc _ _ _)).trans (valueAt_comp _ _ _)

end HigherFusion
