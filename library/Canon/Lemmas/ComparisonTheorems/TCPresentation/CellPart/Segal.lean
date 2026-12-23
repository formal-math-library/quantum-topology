import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.ComparisonTheorems.TCPresentation.CellPart.SliceIndex
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.TensorCat.TC.Presentation
import Canon.TensorCat.TC.Presentation.CellPart

/-!
# The part on given objects and 1-morphisms is a symmetric monoidal uple Segal space

Let `A` be a functor from Segal's category `Γ` to n-uple simplicial spaces.  The part of `A` on a
class of objects and a class of 1-morphisms that are unions of path components has the values of `A`
up to components.  So it inherits the Segal conditions: those in the n directions if the
1-morphisms are closed under composition, and those of `Γ` if both classes contain the units and are
closed under products.

## Main results

* `ComparisonTheorems.TCPresentation.isComponentInclusion_cellPart`: the part is a union of components.
* `ComparisonTheorems.TCPresentation.isNUpleSegal_cellPart`: the Segal conditions in the n directions.
* `ComparisonTheorems.TCPresentation.isWeakEquivalence_pi_lift_cellPart`: the Segal conditions of `Γ`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat
open scoped CategoryTheory.Prod

namespace ComparisonTheorems.TCPresentation

open CobordismLow.DualLink TensorCat

/-- A property of points over `⟨1⟩` that holds for the units and passes to products holds for the
image of a point over `⟨m⟩` under every morphism of `Γ` if it holds for the components of this
point. -/
theorem prop_of_segalMorphism {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {I : (Fin n → SimplexCategory)ᵒᵖ} {P : ((A.obj (1 : ℕ)).obj I) _⦋0⦌ → Prop}
    (hu : ∀ y, P (((A.map unitMorphism).app I).app (op ⦋0⦌) y))
    (hp : ∀ y, P (((A.map (SegalGamma.segalMorphism 2 0)).app I).app (op ⦋0⦌) y) →
      P (((A.map (SegalGamma.segalMorphism 2 1)).app I).app (op ⦋0⦌) y) →
        P (((A.map foldMorphism).app I).app (op ⦋0⦌) y))
    {m : ℕ} (y : ((A.obj m).obj I) _⦋0⦌)
    (hy : ∀ β, P (((A.map (SegalGamma.segalMorphism m β)).app I).app (op ⦋0⦌) y))
    (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)) : P (((A.map φ).app I).app (op ⦋0⦌) y) := by
  have comp : ∀ {l : ℕ} (f : @Quiver.Hom SegalGamma _ m l) (g : @Quiver.Hom SegalGamma _ l (1 : ℕ))
      {φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (_ : f ≫ g = φ),
      ((A.map g).app I).app (op ⦋0⦌) (((A.map f).app I).app (op ⦋0⦌) y) =
        ((A.map φ).app I).app (op ⦋0⦌) y := by
    rintro l f g _ rfl
    rw [A.map_comp]
    rfl
  suffices key : ∀ S : Finset (Fin m), P (((A.map (SegalGamma.ofFun fun β =>
      if β ∈ S then 1 else 0)).app I).app (op ⦋0⦌) y) by
    have hφ : φ = SegalGamma.ofFun fun β =>
        if β ∈ ({β | (φ.hom.toFun β.succ : Fin 2) = 1} : Finset (Fin m)) then 1 else 0 := by
      refine SegalGamma.hom_ext fun j => ?_
      cases j using Fin.cases with
      | zero => exact φ.hom.map_point
      | succ β =>
        have h : ∀ x : Fin 2, x = if x = 1 then 1 else 0 := by decide
        simpa [SegalGamma.ofFun] using h (φ.hom.toFun β.succ)
    rw [hφ]
    exact key _
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine (congrArg P (comp (SegalGamma.ofFun fun _ => 0) unitMorphism
      (SegalGamma.hom_ext fun j => ?_))).mp (hu _)
    cases j using Fin.cases <;> rfl
  | insert s S hs ih =>
    let f : @Quiver.Hom SegalGamma _ m (2 : ℕ) :=
      SegalGamma.ofFun fun β => if β = s then 1 else if β ∈ S then 2 else 0
    refine (congrArg P (comp f foldMorphism ?_)).mp
      (hp (((A.map f).app I).app (op ⦋0⦌) y) ((congrArg P (comp f _ ?_)).mpr (hy s))
        ((congrArg P (comp f _ ?_)).mpr ih))
    all_goals
      refine SegalGamma.hom_ext fun j => ?_
      cases j using Fin.cases with
      | zero => rfl
      | succ β =>
        obtain rfl | h := eq_or_ne β s
        · simp [f, SegalGamma.comp_toFun, SegalGamma.ofFun, foldMorphism, SegalGamma.segalMorphism,
            hs]
        · have h' := Fin.val_ne_of_ne h
          by_cases hS : β ∈ S <;>
            simp [f, SegalGamma.comp_toFun, SegalGamma.ofFun, foldMorphism,
              SegalGamma.segalMorphism, h, h', hS]

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  {P₀ : ((A.obj (1 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ → Prop}
  {P₁ : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌ → Prop}

/-- The points that two vertices of a simplex cut out are joined by a path. -/
theorem π₀_mk_part_eq {k : SegalGamma} {m : (Fin n → SimplexCategory)ᵒᵖ} {Δ : SimplexCategoryᵒᵖ}
    (φ : @Quiver.Hom SegalGamma _ k (1 : ℕ)) {i : Fin n → SimplexCategory} (g : i ⟶ m.unop)
    (v v' : ⦋0⦌ ⟶ Δ.unop) (s : ((A.obj k).obj m).obj Δ) :
    SSet.π₀.mk (picardSubgroupoid.part A φ g v s) =
      SSet.π₀.mk (picardSubgroupoid.part A φ g v' s) := by
  have h := congrArg (SSet.mapπ₀ ((A.map φ).app m ≫ (A.obj (1 : ℕ)).map g.op))
    (π₀_mk_vertex_eq (K := (A.obj k).obj m) (n := Δ.unop) s (v.toOrderHom 0) (v'.toOrderHom 0))
  rw [vertex, vertex, ← SimplexCategory.eq_const_of_zero, ← SimplexCategory.eq_const_of_zero] at h
  exact h

variable (h₀ : ∀ y y', SSet.π₀.mk y = SSet.π₀.mk y' → P₀ y → P₀ y')
  (h₁ : ∀ y y', SSet.π₀.mk y = SSet.π₀.mk y' → P₁ y → P₁ y')

include h₀ h₁

/-- The part on classes of objects and of 1-morphisms that paths do not leave is a union of path
components at every level. -/
theorem isComponentInclusion_cellPart (k : SegalGamma) (m : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentInclusion (((cellPart.inclusion A P₀ P₁).app k).app m) where
  injective _ := Subtype.val_injective
  mem_range := by
    rintro a s v ⟨⟨_, h⟩, rfl⟩
    refine ⟨⟨s, fun φ w => ?_⟩, rfl⟩
    have e : ∀ {i : Fin n → SimplexCategory} (g : i ⟶ m.unop),
        SSet.π₀.mk (picardSubgroupoid.part A φ g (𝟙 _) (((A.obj k).obj m).map v.op s)) =
          SSet.π₀.mk (picardSubgroupoid.part A φ g w s) := fun g => by
      rw [picardSubgroupoid.part_map]
      exact π₀_mk_part_eq φ g _ _ s
    exact ⟨fun g => h₀ _ _ (e g) ((h φ (𝟙 _)).1 g), fun g => h₁ _ _ (e g) ((h φ (𝟙 _)).2 g)⟩

variable (h₂ : ∀ t : ((A.obj (1 : ℕ)).obj (op ((cellIndexFunctor 1 n).obj (⦋2⦌, ⦋0⦌)))) _⦋0⦌,
  P₁ (((A.obj (1 : ℕ)).map ((cellIndexFunctor 1 n).map
    (SimplexCategory.δ 2 ×ₘ 𝟙 ⦋0⦌)).op).app (op ⦋0⦌) t) →
  P₁ (((A.obj (1 : ℕ)).map ((cellIndexFunctor 1 n).map
    (SimplexCategory.δ 0 ×ₘ 𝟙 ⦋0⦌)).op).app (op ⦋0⦌) t) →
  P₁ (((A.obj (1 : ℕ)).map ((cellIndexFunctor 1 n).map
    (SimplexCategory.δ 1 ×ₘ 𝟙 ⦋0⦌)).op).app (op ⦋0⦌) t))

include h₂

/-- The part of a functor to uple Segal spaces has uple Segal spaces as its values if its
1-morphisms are closed under composition. -/
theorem isNUpleSegal_cellPart {k : SegalGamma} (hA : IsNUpleSegal (A.obj k)) :
    IsNUpleSegal ((cellPart A P₀ P₁).obj k) := by
  intro i K
  have hS := hA i K
  have hc := isComponentInclusion_cellPart h₀ h₁ k
  let L := sliceFunctor i K
  have (a : ℕ) : SSet.KanComplex ((A.obj k).obj (L.op.obj (op ⦋a⦌))) := hS.1 a
  refine ⟨fun a => (hc (L.op.obj (op ⦋a⦌))).kanComplex, fun a b => ?_⟩
  refine (hc _).isHomotopyPullback (hc _) (hc _) (hc _) rfl rfl rfl rfl ?_ (hS.2 a b)
  rintro z ⟨⟨_, hz⟩, rfl⟩ ⟨⟨_, hz'⟩, rfl⟩
  refine ⟨⟨z, fun φ v => ?_⟩, rfl⟩
  obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
  have front : ∀ {I : Fin n → SimplexCategory} {P : ((A.obj (1 : ℕ)).obj (op I)) _⦋0⦌ → Prop}
      (_ : ∀ g, P (picardSubgroupoid.part A φ g (𝟙 _) (((A.obj k).map (L.map
        (SimplexCategory.subinterval (n := a + b) 0 a (by omega))).op).app (op ⦋0⦌) z)))
      (g : I ⟶ L.obj ⦋a + b⦌), (∀ x, ((g i).toOrderHom x : ℕ) ≤ a) →
        P (picardSubgroupoid.part A φ g (𝟙 _) z) := fun {I P} h g hg => by
    obtain ⟨g', rfl⟩ := exists_comp_front i K g hg
    exact (congrArg P (picardSubgroupoid.part_index A φ _ g' (𝟙 _) z)).mp (h g')
  have back : ∀ {I : Fin n → SimplexCategory} {P : ((A.obj (1 : ℕ)).obj (op I)) _⦋0⦌ → Prop}
      (_ : ∀ g, P (picardSubgroupoid.part A φ g (𝟙 _) (((A.obj k).map (L.map
        (SimplexCategory.subinterval (n := a + b) a b le_rfl)).op).app (op ⦋0⦌) z)))
      (g : I ⟶ L.obj ⦋a + b⦌), (∀ x, a ≤ ((g i).toOrderHom x : ℕ)) →
        P (picardSubgroupoid.part A φ g (𝟙 _) z) := fun {I P} h g hg => by
    obtain ⟨g', rfl⟩ := exists_comp_back i K g hg
    exact (congrArg P (picardSubgroupoid.part_index A φ _ g' (𝟙 _) z)).mp (h g')
  refine ⟨fun g => ?_, fun g => ?_⟩
  all_goals
    by_cases hx : ∀ x, ((g i).toOrderHom x : ℕ) ≤ a
    · exact front (by first | exact (hz φ (𝟙 _)).1 | exact (hz φ (𝟙 _)).2) g hx
    by_cases hy : ∀ x, a ≤ ((g i).toOrderHom x : ℕ)
    · exact back (by first | exact (hz' φ (𝟙 _)).1 | exact (hz' φ (𝟙 _)).2) g hy
    simp only [not_forall, not_le] at hx hy
    obtain ⟨x, hx⟩ := hx
    obtain ⟨y, hy⟩ := hy
  · obtain rfl : x = y := Subsingleton.elim (α := Fin 1) x y
    omega
  · obtain ⟨t, rfl, ht, ht'⟩ := exists_triangle i K (N := a + b) ⟨a, by omega⟩ g hy hx
    have key : ∀ {I : Fin n → SimplexCategory} (f : I ⟶ (cellIndexFunctor 1 n).obj (⦋2⦌, ⦋0⦌)),
        ((A.obj (1 : ℕ)).map f.op).app (op ⦋0⦌) (picardSubgroupoid.part A φ t (𝟙 _) z) =
          picardSubgroupoid.part A φ (f ≫ t) (𝟙 _) z := fun f => by
      unfold picardSubgroupoid.part
      rw [op_comp, Functor.map_comp]
      rfl
    have := h₂ (picardSubgroupoid.part A φ t (𝟙 _) z)
    rw [key, key, key] at this
    exact this (front (hz φ (𝟙 _)).2 _ ht) (back (hz' φ (𝟙 _)).2 _ ht')

omit h₂

/-- The Segal maps of the part are weak equivalences if those of the functor are and the classes of
objects and of 1-morphisms contain the units and are closed under products. -/
theorem isWeakEquivalence_pi_lift_cellPart
    (hu₀ : ∀ y, P₀ (((A.map unitMorphism).app _).app (op ⦋0⦌) y))
    (hp₀ : ∀ y, P₀ (((A.map (SegalGamma.segalMorphism 2 0)).app _).app (op ⦋0⦌) y) →
      P₀ (((A.map (SegalGamma.segalMorphism 2 1)).app _).app (op ⦋0⦌) y) →
        P₀ (((A.map foldMorphism).app _).app (op ⦋0⦌) y))
    (hu₁ : ∀ y, P₁ (((A.map unitMorphism).app _).app (op ⦋0⦌) y))
    (hp₁ : ∀ y, P₁ (((A.map (SegalGamma.segalMorphism 2 0)).app _).app (op ⦋0⦌) y) →
      P₁ (((A.map (SegalGamma.segalMorphism 2 1)).app _).app (op ⦋0⦌) y) →
        P₁ (((A.map foldMorphism).app _).app (op ⦋0⦌) y))
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)) {m : ℕ} {K : (Fin n → SimplexCategory)ᵒᵖ}
    (hA : IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app K)) :
    IsWeakEquivalence
      (Limits.Pi.lift fun β : Fin m =>
        ((cellPart A P₀ P₁).map (SegalGamma.segalMorphism m β)).app K) := by
  have := kA m K
  have := kA (1 : ℕ) K
  refine IsComponentInclusion.isWeakEquivalence_pi_lift
    (isComponentInclusion_cellPart h₀ h₁ _ K) (fun _ => isComponentInclusion_cellPart h₀ h₁ _ K)
    (fun _ => rfl) (fun z hz => ?_) hA
  refine ⟨⟨z, fun φ v => ?_⟩, rfl⟩
  obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
  have part_eq : ∀ {I : Fin n → SimplexCategory} (g : I ⟶ K.unop)
      (φ : @Quiver.Hom SegalGamma _ m (1 : ℕ)), picardSubgroupoid.part A φ g (𝟙 _) z =
        ((A.map φ).app (op I)).app (op ⦋0⦌) (((A.obj m).map g.op).app (op ⦋0⦌) z) := fun g φ => by
    unfold picardSubgroupoid.part
    rw [op_id, CategoryTheory.Functor.map_id]
    exact (congrArg (fun α => α.app (op ⦋0⦌) z) ((A.map φ).naturality g.op)).symm
  have comp : ∀ {I : Fin n → SimplexCategory} (g : I ⟶ K.unop) (β : Fin m),
      picardSubgroupoid.part A (𝟙 _) g (𝟙 _)
        (((A.map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) z) =
        ((A.map (SegalGamma.segalMorphism m β)).app (op I)).app (op ⦋0⦌)
          (((A.obj m).map g.op).app (op ⦋0⦌) z) := fun g β => by
    rw [picardSubgroupoid.part_gamma, Category.comp_id]
    exact part_eq g _
  have hz' : ∀ β, ((A.map (SegalGamma.segalMorphism m β)).app K).app (op ⦋0⦌) z ∈
      (cellPart.level A P₀ P₁ (1 : ℕ) K).obj (op ⦋0⦌) := fun β => by
    obtain ⟨⟨_, h⟩, rfl⟩ := hz β
    exact h
  exact ⟨fun g => (congrArg P₀ (part_eq g φ)).mpr (prop_of_segalMorphism hu₀ hp₀ _
      (fun β => (congrArg P₀ (comp g β)).mp ((hz' β (𝟙 _) (𝟙 _)).1 g)) φ),
    fun g => (congrArg P₁ (part_eq g φ)).mpr (prop_of_segalMorphism hu₁ hp₁ _
      (fun β => (congrArg P₁ (comp g β)).mp ((hz' β (𝟙 _) (𝟙 _)).2 g)) φ)⟩

end ComparisonTheorems.TCPresentation
