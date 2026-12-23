/-
Presheaves of modules that satisfy linear relations and exactness conditions.
-/
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Generator.Presheaf
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.OrthogonalReflection
import Mathlib.CategoryTheory.Presentable.Presheaf

/-!
# Presheaves with linear relations and exactness conditions

A *linear sketch* on a small category `P` lists morphisms that are to become sums and multiples
of others, pairs of morphisms that are to become a morphism and its cokernel projection, and
morphisms that are to become invertible.  The presheaves of `k`-modules on `P` that satisfy
these conditions contravariantly form a reflective subcategory of all presheaves, so they have
all small colimits.

* `ComparisonTheorems.TCPresentation.LinSketch`: linear sketches.
* `ComparisonTheorems.TCPresentation.LinSketch.Sat`: the presheaves that satisfy a sketch.
* `ComparisonTheorems.TCPresentation.LinSketch.sat_iff_isLocal`: the condition is orthogonality to a
  small family of maps.
* `ComparisonTheorems.TCPresentation.LinSketch.isRightAdjoint_ι`: the subcategory is reflective.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable (k : Type u) [CommRing k] (P : Type u) [SmallCategory P]

/-- A presheaf of modules. -/
abbrev ModPresheaf : Type (u + 1) :=
  Pᵒᵖ ⥤ ModuleCat.{u} k

variable {k P}

/-- The free presheaf on an object. -/
def free (p : P) : ModPresheaf k P :=
  Presheaf.freeYoneda p (ModuleCat.of k k)

/-- Maps out of the free presheaf on an object are elements at that object. -/
def elemEquiv {p : P} {H : ModPresheaf k P} : (free p ⟶ H) ≃ H.obj (op p) :=
  Presheaf.freeYonedaHomEquiv.trans
    (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf k k _).toEquiv)

/-- Elements are natural in the presheaf. -/
theorem elemEquiv_comp {p : P} {H H' : ModPresheaf k P} (x : free p ⟶ H) (f : H ⟶ H') :
    elemEquiv (x ≫ f) = f.app (op p) (elemEquiv x) := by
  have h := Presheaf.freeYonedaHomEquiv_comp x f
  exact congrArg (fun t : ModuleCat.of k k ⟶ H'.obj (op p) => t (1 : k)) h

/-- The map of free presheaves given by a morphism. -/
def freeMap {p q : P} (g : p ⟶ q) : (free p : ModPresheaf k P) ⟶ free q :=
  elemEquiv.symm ((free q).map g.op (elemEquiv (𝟙 (free q))))

/-- Precomposition with a map of free presheaves restricts elements. -/
theorem elemEquiv_freeMap_comp {p q : P} (g : p ⟶ q) {H : ModPresheaf k P}
    (x : free q ⟶ H) : elemEquiv (freeMap g ≫ x) = H.map g.op (elemEquiv x) := by
  rw [elemEquiv_comp, freeMap, Equiv.apply_symm_apply, NatTrans.naturality_apply,
    ← elemEquiv_comp, Category.id_comp]

/-- Elements add. -/
theorem elemEquiv_add {p : P} {H : ModPresheaf k P} (x y : free p ⟶ H) :
    elemEquiv (x + y) = elemEquiv x + elemEquiv y := by
  rw [← Category.id_comp (x + y), elemEquiv_comp]
  rw [← Category.id_comp x, ← Category.id_comp y, elemEquiv_comp, elemEquiv_comp]
  simp

/-- Elements scale. -/
theorem elemEquiv_smul {p : P} {H : ModPresheaf k P} (r : k) (x : free p ⟶ H) :
    elemEquiv (r • x) = r • elemEquiv x := by
  rw [← Category.id_comp (r • x), elemEquiv_comp]
  rw [← Category.id_comp x, elemEquiv_comp]
  simp

/-- The zero map has the zero element. -/
theorem elemEquiv_zero {p : P} {H : ModPresheaf k P} :
    elemEquiv (0 : free p ⟶ H) = 0 := by
  have h := elemEquiv_add (0 : free p ⟶ H) 0
  simpa using h

/-- Elements subtract. -/
theorem elemEquiv_sub {p : P} {H : ModPresheaf k P} (x y : free p ⟶ H) :
    elemEquiv (x - y) = elemEquiv x - elemEquiv y := by
  rw [eq_sub_iff_add_eq, ← elemEquiv_add, sub_add_cancel]

/-- The element of a defect of additivity. -/
theorem elemEquiv_additivity_comp {p q : P} (g g₁ g₂ : p ⟶ q) {H : ModPresheaf k P}
    (x : H.obj (op q)) :
    elemEquiv ((freeMap g - (freeMap g₁ + freeMap g₂)) ≫ elemEquiv.symm x) =
      H.map g.op x - (H.map g₁.op x + H.map g₂.op x) := by
  simp only [Preadditive.sub_comp, Preadditive.add_comp, elemEquiv_sub, elemEquiv_add,
    elemEquiv_freeMap_comp, Equiv.apply_symm_apply]

/-- The element of a defect of homogeneity. -/
theorem elemEquiv_homogeneity_comp {p q : P} (r : k) (g g₁ : p ⟶ q) {H : ModPresheaf k P}
    (x : H.obj (op q)) :
    elemEquiv ((freeMap g - r • freeMap g₁) ≫ elemEquiv.symm x) =
      H.map g.op x - r • H.map g₁.op x := by
  simp only [Preadditive.sub_comp, Linear.smul_comp, elemEquiv_sub, elemEquiv_smul,
    elemEquiv_freeMap_comp, Equiv.apply_symm_apply]

/-- Orthogonality to a quotient map is vanishing on what is divided out. -/
theorem bijective_cokernel_π_comp_iff {p q : ModPresheaf k P} (d : p ⟶ q)
    (H : ModPresheaf k P) :
    Function.Bijective (fun g : cokernel d ⟶ H => cokernel.π d ≫ g) ↔
      ∀ x : q ⟶ H, d ≫ x = 0 := by
  refine ⟨fun h x => ?_, fun h => ⟨fun g g' hg => (cancel_epi (cokernel.π d)).1 hg,
    fun x => ⟨cokernel.desc d x (h x), cokernel.π_desc _ _ _⟩⟩⟩
  obtain ⟨g, rfl⟩ := h.2 x
  rw [cokernel.condition_assoc, zero_comp]

/-- The free maps of two composable morphisms compose. -/
theorem freeMap_comp {p₀ p₁ p₂ : P} (f : p₀ ⟶ p₁) (g : p₁ ⟶ p₂) :
    (freeMap f : (free p₀ : ModPresheaf k P) ⟶ _) ≫ freeMap g = freeMap (f ≫ g) := by
  apply elemEquiv.injective
  conv_rhs => rw [← Category.comp_id (freeMap (f ≫ g))]
  rw [elemEquiv_freeMap_comp, elemEquiv_freeMap_comp]
  conv_lhs => rw [← Category.comp_id (freeMap g), elemEquiv_freeMap_comp]
  rw [op_comp, Functor.map_comp]
  rfl

/-- The comparison that makes elements killed by `f` come uniquely from elements at the target
of `g`. -/
def cokernelComparison {p₀ p₁ p₂ : P} (f : p₀ ⟶ p₁) (g : p₁ ⟶ p₂) :
    cokernel (freeMap f : (free p₀ : ModPresheaf k P) ⟶ _) ⟶
      cokernel (freeMap (f ≫ g) : (free p₀ : ModPresheaf k P) ⟶ _) :=
  cokernel.map _ _ (𝟙 _) (freeMap g) ((freeMap_comp f g).trans (Category.id_comp _).symm)

/-- Orthogonality to a comparison of cokernels, in elements. -/
theorem bijective_cokernelComparison_comp_iff {p₀ p₁ p₂ : P} (f : p₀ ⟶ p₁) (g : p₁ ⟶ p₂)
    (H : ModPresheaf k P) (hz : ∀ y : H.obj (op p₂), H.map (f ≫ g).op y = 0) :
    Function.Bijective (fun h => cokernelComparison f g ≫ h :
        (cokernel (freeMap (f ≫ g)) ⟶ H) → _) ↔
      ∀ x : H.obj (op p₁), H.map f.op x = 0 → ∃! y, H.map g.op y = x := by
  have hd : ∀ y : free p₂ ⟶ H, freeMap (f ≫ g) ≫ y = 0 := fun y => elemEquiv.injective <| by
    rw [elemEquiv_freeMap_comp, hz, elemEquiv_zero]
  have hk : ∀ x : free p₁ ⟶ H, freeMap f ≫ x = 0 ↔ H.map f.op (elemEquiv x) = 0 := fun x => by
    rw [← elemEquiv.injective.eq_iff, elemEquiv_freeMap_comp, elemEquiv_zero]
  have hg : ∀ t : cokernel (freeMap (f ≫ g)) ⟶ H,
      elemEquiv (cokernel.π (freeMap f) ≫ cokernelComparison f g ≫ t) =
        H.map g.op (elemEquiv (cokernel.π (freeMap (f ≫ g)) ≫ t)) := fun t => by
    rw [cokernelComparison, cokernel.π_desc_assoc, Category.assoc, elemEquiv_freeMap_comp]
  constructor
  · intro h x hx
    obtain ⟨x, rfl⟩ := elemEquiv.surjective x
    obtain ⟨t, ht⟩ := h.2 (cokernel.desc _ x ((hk x).2 hx))
    refine ⟨elemEquiv (cokernel.π _ ≫ t), ?_, ?_⟩
    · exact (hg t).symm.trans (congrArg elemEquiv
        ((congrArg (cokernel.π (freeMap f) ≫ ·) ht).trans (cokernel.π_desc _ _ _)))
    · intro y hy
      obtain ⟨y, rfl⟩ := elemEquiv.surjective y
      have : cokernel.desc _ y (hd y) = t := h.1 <| (cancel_epi (cokernel.π (freeMap f))).1 <| by
        apply elemEquiv.injective
        dsimp only
        rw [hg, cokernel.π_desc, hy]
        exact congrArg elemEquiv
          ((congrArg (cokernel.π (freeMap f) ≫ ·) ht).trans (cokernel.π_desc _ _ _)).symm
      rw [← this, cokernel.π_desc]
  · intro h
    refine ⟨fun s t hst => (cancel_epi (cokernel.π (freeMap (f ≫ g)))).1 ?_, fun x => ?_⟩
    · apply elemEquiv.injective
      obtain ⟨y, -, hu⟩ := h (H.map g.op (elemEquiv (cokernel.π _ ≫ t))) (by
        rw [← Functor.map_comp_apply, ← op_comp, hz])
      refine (hu _ ?_).trans (hu _ rfl).symm
      exact (hg s).symm.trans
        ((congrArg (fun e => elemEquiv (cokernel.π (freeMap f) ≫ e)) hst).trans (hg t))
    · obtain ⟨y, hy, -⟩ := h _ ((hk (cokernel.π _ ≫ x)).1 (by simp))
      refine ⟨cokernel.desc _ (elemEquiv.symm y) (hd _),
        (cancel_epi (cokernel.π (freeMap f))).1 (elemEquiv.injective ?_)⟩
      dsimp only
      rw [hg, cokernel.π_desc, Equiv.apply_symm_apply, hy]

/-- Orthogonality to the free map of a morphism, in elements. -/
theorem bijective_freeMap_comp_iff {p q : P} (f : p ⟶ q) (H : ModPresheaf k P) :
    Function.Bijective (fun h => freeMap f ≫ h : (free q ⟶ H) → _) ↔
      Function.Bijective (H.map f.op) := by
  have e : (elemEquiv ∘ fun h : free q ⟶ H => freeMap f ≫ h) = H.map f.op ∘ elemEquiv :=
    funext fun x => elemEquiv_freeMap_comp f x
  rw [← elemEquiv.bijective.of_comp_iff', e, Function.Bijective.of_comp_iff _ elemEquiv.bijective]

variable (k P) in
/-- A linear sketch on a small category: conditions of linearity and exactness on its
morphisms. -/
structure LinSketch where
  /-- `add f g h`: the morphism `h` is to become the sum of `f` and `g`. -/
  add {p q : P} (f g h : p ⟶ q) : Prop
  /-- `smul r f g`: the morphism `g` is to become the multiple of `f` by `r`. -/
  smul {p q : P} (r : k) (f g : p ⟶ q) : Prop
  /-- `coker f g`: the morphism `g` is to become the cokernel projection of `f`. -/
  coker {p q r : P} (f : p ⟶ q) (g : q ⟶ r) : Prop
  /-- `inv f`: the morphism `f` is to become invertible. -/
  inv {p q : P} (f : p ⟶ q) : Prop
  /-- The composite of a morphism and its cokernel projection is to become zero. -/
  smul_zero_of_coker {p q r : P} {f : p ⟶ q} {g : q ⟶ r} (h : coker f g) :
    smul 0 (f ≫ g) (f ≫ g)

namespace LinSketch

variable (S : LinSketch k P)

/-- A presheaf satisfies a linear sketch if it satisfies its conditions contravariantly. -/
structure Sat (H : ModPresheaf k P) : Prop where
  /-- Sums act as sums. -/
  add {p q : P} {f g h : p ⟶ q} (w : S.add f g h) (x : H.obj (op q)) :
    H.map h.op x = H.map f.op x + H.map g.op x
  /-- Multiples act as multiples. -/
  smul {p q : P} {r : k} {f g : p ⟶ q} (w : S.smul r f g) (x : H.obj (op q)) :
    H.map g.op x = r • H.map f.op x
  /-- An element killed by a morphism comes uniquely from its cokernel. -/
  coker {p q r : P} {f : p ⟶ q} {g : q ⟶ r} (w : S.coker f g) (x : H.obj (op q)) :
    H.map f.op x = 0 → ∃! y, H.map g.op y = x
  /-- Inverted morphisms act bijectively. -/
  inv {p q : P} {f : p ⟶ q} (w : S.inv f) : Function.Bijective (H.map f.op)

/-- The conditions of a linear sketch. -/
inductive Index : Type u
  /-- A sum. -/
  | add {p q : P} (f g h : p ⟶ q) (w : S.add f g h)
  /-- A multiple. -/
  | smul {p q : P} (r : k) (f g : p ⟶ q) (w : S.smul r f g)
  /-- A cokernel. -/
  | coker {p q r : P} (f : p ⟶ q) (g : q ⟶ r) (w : S.coker f g)
  /-- An inverted morphism. -/
  | inv {p q : P} (f : p ⟶ q) (w : S.inv f)

variable {S}

/-- The map of presheaves to which a condition asks orthogonality. -/
def Index.arrow : S.Index → Arrow (ModPresheaf k P)
  | .add f g h _ => Arrow.mk (cokernel.π (freeMap h - (freeMap f + freeMap g)))
  | .smul r f g _ => Arrow.mk (cokernel.π (freeMap g - r • freeMap f))
  | .coker f g _ => Arrow.mk (cokernelComparison f g)
  | .inv f _ => Arrow.mk (freeMap f)

variable (S)

/-- The maps to which the presheaves that satisfy a sketch are orthogonal. -/
def maps : MorphismProperty (ModPresheaf k P) :=
  MorphismProperty.ofHoms fun i : S.Index => i.arrow.hom

variable {S}

/-- Orthogonality to a defect, in elements. -/
theorem bijective_defect_comp_iff {p q : P} (d : (free p : ModPresheaf k P) ⟶ free q)
    (H : ModPresheaf k P) :
    Function.Bijective (fun g : cokernel d ⟶ H => cokernel.π d ≫ g) ↔
      ∀ x : H.obj (op q), elemEquiv (d ≫ elemEquiv.symm x) = 0 := by
  rw [bijective_cokernel_π_comp_iff]
  refine ⟨fun h x => by rw [h, elemEquiv_zero], fun h x => elemEquiv.injective ?_⟩
  rw [← elemEquiv.symm_apply_apply x, h, elemEquiv_zero]

/-- Satisfying a linear sketch is orthogonality to the family of maps. -/
theorem sat_iff_isLocal (H : ModPresheaf k P) : S.Sat H ↔ S.maps.isLocal H := by
  constructor
  · rintro h X Y m ⟨i⟩
    cases i with
    | add f g h' w =>
      refine (bijective_defect_comp_iff _ _).2 fun x => ?_
      exact (elemEquiv_additivity_comp _ _ _ x).trans (sub_eq_zero.2 (h.add w x))
    | smul r f g w =>
      refine (bijective_defect_comp_iff _ _).2 fun x => ?_
      exact (elemEquiv_homogeneity_comp _ _ _ x).trans (sub_eq_zero.2 (h.smul w x))
    | coker f g w =>
      refine (bijective_cokernelComparison_comp_iff f g H fun y => ?_).2 (h.coker w)
      rw [h.smul (S.smul_zero_of_coker w), zero_smul]
    | inv f w => exact (bijective_freeMap_comp_iff f H).2 (h.inv w)
  · intro h
    have hs : ∀ {p q : P} {r : k} {f g : p ⟶ q} (_ : S.smul r f g) (x : H.obj (op q)),
        H.map g.op x = r • H.map f.op x := fun {_ _ _ _ _} w x => by
      exact sub_eq_zero.1 ((elemEquiv_homogeneity_comp _ _ _ x).symm.trans
        ((bijective_defect_comp_iff _ _).1 (h _ ⟨Index.smul _ _ _ w⟩) x))
    exact
      { add := fun w x => by
          exact sub_eq_zero.1 ((elemEquiv_additivity_comp _ _ _ x).symm.trans
            ((bijective_defect_comp_iff _ _).1 (h _ ⟨Index.add _ _ _ w⟩) x))
        smul := hs
        coker := fun {_ _ _ f g} w =>
          (bijective_cokernelComparison_comp_iff f g H fun y => by
            rw [hs (S.smul_zero_of_coker w), zero_smul]).1 (h _ ⟨Index.coker f g w⟩)
        inv := fun {_ _ f} w => (bijective_freeMap_comp_iff f H).1 (h _ ⟨Index.inv f w⟩) }

/-- A free presheaf is finitely presentable. -/
theorem isFinitelyPresentable_free (p : P) :
    IsFinitelyPresentable.{u} (free p : ModPresheaf k P) := by
  have : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
    rw [isFinitelyPresentable_iff_preservesFilteredColimits]
    refine ⟨fun J _ _ => preservesColimitsOfShape_of_natIso
      (NatIso.ofComponents (fun M => (ModuleCat.homEquiv.trans
        (LinearMap.ringLmapEquivSelf k k M).toEquiv).toIso.symm) fun g => by
          ext x
          apply ModuleCat.hom_ext
          ext
          simp [ModuleCat.homEquiv] :
          forget (ModuleCat.{u} k) ≅ _)⟩
  unfold free
  infer_instance

variable (S)

/-- The presheaves that satisfy a linear sketch, as a property of presheaves. -/
def sat : ObjectProperty (ModPresheaf k P) :=
  S.Sat

/-- The presheaves that satisfy a linear sketch are a reflective subcategory of all
presheaves. -/
theorem isRightAdjoint_ι : S.sat.ι.IsRightAdjoint := by
  have : S.sat = S.maps.isLocal := funext fun H => propext (sat_iff_isLocal H)
  rw [this]
  have : Fact (Cardinal.aleph0 : Cardinal.{u}).IsRegular := Cardinal.fact_isRegular_aleph0
  have hf := fun p => isFinitelyPresentable_free (k := k) (P := P) p
  have hc : ∀ {p q : P} (d : (free p : ModPresheaf k P) ⟶ free q),
      IsFinitelyPresentable.{u} (cokernel d) := fun {p q} d => by
    have : ∀ j, IsFinitelyPresentable.{u} ((parallelPair d 0).obj j) := by
      rintro (_ | _) <;> dsimp <;> infer_instance
    exact isCardinalPresentable_of_isColimit _ (colimit.isColimit (parallelPair d 0)) _
      (hasCardinalLT_of_finite _ _ le_rfl)
  have : MorphismProperty.IsSmall.{u} S.maps := by
    unfold maps
    infer_instance
  refine MorphismProperty.isRightAdjoint_ι_isLocal _ Cardinal.aleph0 fun X Y f hi => ?_
  rcases hi with ⟨i⟩
  cases i with
  | add f g h w => exact ⟨hf _, hc _⟩
  | smul r f g w => exact ⟨hf _, hc _⟩
  | coker f g w => exact ⟨hc _, hc _⟩
  | inv f w => exact ⟨hf _, hf _⟩

end LinSketch

end ComparisonTheorems.TCPresentation

end
