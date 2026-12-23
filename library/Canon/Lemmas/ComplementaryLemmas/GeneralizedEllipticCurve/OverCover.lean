import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Open covers in the category of schemes over a base

A family of open immersions over `S` that covers its target is kept by products, and morphisms over
`S` glue along it.  An action of a group scheme can be given on the members of such covers.
-/

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas

variable {S : Scheme.{u}}

/-- A family of open immersions over `S` that covers its target. -/
structure IsOverCover {ι : Type v} {U : ι → Over S} {X : Over S} (j : ∀ i, U i ⟶ X) : Prop where
  /-- Every member is an open immersion. -/
  isOpenImmersion (i : ι) : IsOpenImmersion (j i).left
  /-- Every point of the target is in the image of a member. -/
  exists_eq (x : X.left) : ∃ i y, (j i).left y = x

namespace IsOverCover

variable {ι : Type v} {U : ι → Over S} {X Y : Over S} {j : ∀ i, U i ⟶ X} (h : IsOverCover j)

include h

/-- The family as an open cover. -/
def openCover : X.left.OpenCover where
  I₀ := ι
  X i := (U i).left
  f i := (j i).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨h.exists_eq, h.isOpenImmersion⟩

/-- Morphisms that agree on the members agree. -/
theorem hom_ext {f g : X ⟶ Y} (w : ∀ i, j i ≫ f = j i ≫ g) : f = g :=
  Over.OverMorphism.ext (h.openCover.hom_ext _ _ fun i => congrArg CommaMorphism.left (w i))

/-- Compatible morphisms on the members glue. -/
theorem exists_desc (f : ∀ i, U i ⟶ Y) (w : ∀ (i k : ι) (T : Over S) (a : T ⟶ U i) (b : T ⟶ U k),
    a ≫ j i = b ≫ j k → a ≫ f i = b ≫ f k) : ∃ g : X ⟶ Y, ∀ i, j i ≫ g = f i := by
  have hw (i k : ι) : pullback.fst (j i).left (j k).left ≫ (f i).left =
      pullback.snd _ _ ≫ (f k).left := by
    have e : pullback.fst (j i).left (j k).left ≫ (U i).hom =
        pullback.snd (j i).left (j k).left ≫ (U k).hom := by
      rw [← Over.w (j i), ← Over.w (j k), pullback.condition_assoc]
    exact congrArg CommaMorphism.left (w i k (Over.mk (pullback.fst (j i).left (j k).left ≫
      (U i).hom)) (Over.homMk (pullback.fst _ _) rfl) (Over.homMk (pullback.snd _ _) e.symm)
        (Over.OverMorphism.ext pullback.condition))
  refine ⟨Over.homMk (h.openCover.glueMorphisms (fun i => (f i).left) hw)
    (h.openCover.hom_ext _ _ fun i => ?_), fun i => Over.OverMorphism.ext
      (h.openCover.ι_glueMorphisms _ hw i)⟩
  rw [← Category.assoc, h.openCover.ι_glueMorphisms _ hw i]
  exact (Over.w (f i)).trans (Over.w (j i)).symm

/-- The morphism glued from compatible morphisms on the members. -/
def desc (f : ∀ i, U i ⟶ Y) (w : ∀ (i k : ι) (T : Over S) (a : T ⟶ U i) (b : T ⟶ U k),
    a ≫ j i = b ≫ j k → a ≫ f i = b ≫ f k) : X ⟶ Y :=
  (h.exists_desc f w).choose

/-- The glued morphism on a member. -/
@[reassoc]
theorem ι_desc (f : ∀ i, U i ⟶ Y) (w : ∀ (i k : ι) (T : Over S) (a : T ⟶ U i) (b : T ⟶ U k),
    a ≫ j i = b ≫ j k → a ≫ f i = b ≫ f k) (i : ι) : j i ≫ h.desc f w = f i :=
  (h.exists_desc f w).choose_spec i

/-- Products of the members of two covers cover the product. -/
theorem tensorHom {κ : Type v} {V : κ → Over S} {Z : Over S} {l : ∀ k, V k ⟶ Z}
    (h' : IsOverCover l) : IsOverCover fun p : ι × κ => j p.1 ⊗ₘ l p.2 where
  isOpenImmersion p := by
    have := h.isOpenImmersion p.1
    have := h'.isOpenImmersion p.2
    rw [Over.tensorHom_left]
    infer_instance
  exists_eq x := by
    obtain ⟨i, y, hy⟩ := h.exists_eq ((fst X Z).left x)
    obtain ⟨k, z, hz⟩ := h'.exists_eq ((snd X Z).left x)
    refine ⟨(i, k), ?_⟩
    have := Scheme.Pullback.range_map (U i).hom (V k).hom X.hom Z.hom (j i).left (l k).left (𝟙 S)
      (by simp) (by simp)
    have hx : x ∈ Set.range (j i ⊗ₘ l k).left := by
      rw [Over.tensorHom_left]
      exact this ▸ ⟨⟨y, hy⟩, z, hz⟩
    exact hx

end IsOverCover

/-- A global function is a unit if the open set where it is invertible is everything. -/
theorem isUnit_iff_basicOpen_eq_top {X : Scheme.{u}} (r : Γ(X, ⊤)) :
    IsUnit r ↔ X.basicOpen r = ⊤ :=
  ⟨fun h => Scheme.basicOpen_of_isUnit _ h, fun h => RingedSpace.isUnit_of_isUnit_germ _ _ _
    fun x _ => (Scheme.mem_basicOpen_top X r x).1 (h.ge trivial)⟩

/-- A morphism to `Y` that is the universal one along which a function `r` becomes a unit is an open
immersion onto the open set where `r` is a unit. -/
theorem isOpenImmersion_of_isUnit {X Y : Over S} (f : X ⟶ Y) (r : Γ(Y.left, ⊤))
    (hr : IsUnit (f.left.appTop r))
    (h : ∀ (T : Over S) (u : T ⟶ Y), IsUnit (u.left.appTop r) → ∃! v : T ⟶ X, v ≫ f = u) :
    IsOpenImmersion f.left ∧ Set.range f.left = Y.left.basicOpen r := by
  let ι := (Y.left.basicOpen r).ι
  have hι : Set.range ι = Y.left.basicOpen r := Scheme.Opens.range_ι _
  have hu : IsUnit (ι.appTop r) := by
    rw [isUnit_iff_basicOpen_eq_top, ← Scheme.preimage_basicOpen_top]
    exact Scheme.Opens.ι_preimage_self _
  have hf : Set.range f.left ⊆ Set.range ι := by
    rw [hι]
    rintro _ ⟨x, rfl⟩
    have h1 := (isUnit_iff_basicOpen_eq_top _).1 hr
    rw [← Scheme.preimage_basicOpen_top] at h1
    exact h1.ge trivial
  let g := IsOpenImmersion.lift ι f.left hf
  have hg : g ≫ ι = f.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨v, hv, -⟩ := h (Over.mk (ι ≫ Y.hom)) (Over.homMk ι rfl) hu
  have hv' : v.left ≫ f.left = ι := congrArg CommaMorphism.left hv
  have h1 : v.left ≫ g = 𝟙 _ := by
    rw [← cancel_mono ι, Category.assoc, hg, hv', Category.id_comp]
  have h2 : g ≫ v.left = 𝟙 _ := by
    have hw : g ≫ ι ≫ Y.hom = X.hom := by rw [← Category.assoc, hg, Over.w]
    exact congrArg CommaMorphism.left ((h X f hr).unique
      (y₁ := Over.homMk (U := X) (V := Over.mk (ι ≫ Y.hom)) g hw ≫ v) (y₂ := 𝟙 X)
      (Over.OverMorphism.ext ((Category.assoc _ _ _).trans ((congrArg (g ≫ ·) hv').trans hg)))
      (Category.id_comp f))
  have : IsIso g := ⟨v.left, h2, h1⟩
  refine ⟨hg ▸ inferInstance, ?_⟩
  rw [← hι, ← hg, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (Scheme.Hom.surjective g).range_eq, Set.image_univ]

/-- A morphism from the spectrum of a local ring lands in every open set that contains the image of
the closed point. -/
theorem range_subset_of_closedPoint_mem {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
    (f : Spec R ⟶ X) (U : X.Opens) (h : f (IsLocalRing.closedPoint R) ∈ U) :
    Set.range f ⊆ U := by
  have hU : f ⁻¹ᵁ U = ⊤ := (IsLocalRing.closedPoint_mem_iff _).1 h
  rintro _ ⟨z, rfl⟩
  exact hU.ge (Set.mem_univ z)

/-- A morphism from the spectrum of a local ring lands in an open subscheme that contains the image
of the closed point. -/
theorem exists_comp_eq_of_closedPoint {S : Scheme.{u}} {U X : Over S} (j : U ⟶ X)
    [IsOpenImmersion j.left] {R : CommRingCat.{u}} [IsLocalRing R] (s : Spec R ⟶ S)
    (f : Over.mk s ⟶ X) (h : f.left (IsLocalRing.closedPoint R) ∈ Set.range j.left) :
    ∃ g, g ≫ j = f := by
  have hr : Set.range f.left ⊆ Set.range j.left :=
    range_subset_of_closedPoint_mem f.left j.left.opensRange h
  refine ⟨Over.homMk (IsOpenImmersion.lift j.left f.left hr) ?_,
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  rw [← Over.w j, ← Category.assoc, IsOpenImmersion.lift_fac, Over.w]

/-- A morphism from the spectrum of a local ring lands in a member of every open cover. -/
theorem IsOverCover.exists_comp_eq {S : Scheme.{u}} {ι : Type v} {U : ι → Over S} {X : Over S}
    {j : ∀ i, U i ⟶ X} (h : IsOverCover j) {R : CommRingCat.{u}} [IsLocalRing R]
    (s : Spec R ⟶ S) (f : Over.mk s ⟶ X) : ∃ i g, g ≫ j i = f := by
  obtain ⟨i, y, hy⟩ := h.exists_eq (f.left (IsLocalRing.closedPoint R))
  have := h.isOpenImmersion i
  exact ⟨i, exists_comp_eq_of_closedPoint (j i) s f ⟨y, hy⟩⟩

section Action

open scoped MonObj

variable {A B : Type v} {H : A → Over S} {U : B → Over S} {G X : Over S} [MonObj G]
  {κ : ∀ a, H a ⟶ G} {j : ∀ i, U i ⟶ X}

/-- A morphism `G ⊗ X ⟶ X` that satisfies the laws of an action on the members of covers of `G` and
`X` is an action. -/
@[instance_reducible]
def modObjOfCover (hκ : IsOverCover κ) (hj : IsOverCover j) (act : G ⊗ X ⟶ X)
    (h₁ : ∀ i, lift (1 : U i ⟶ G) (j i) ≫ act = j i)
    (h₂ : ∀ (a b : A) (i : B) (T : Over S) (g : T ⟶ H a) (h : T ⟶ H b) (x : T ⟶ U i),
      lift (g ≫ κ a * h ≫ κ b) (x ≫ j i) ≫ act =
        lift (g ≫ κ a) (lift (h ≫ κ b) (x ≫ j i) ≫ act) ≫ act) : ModObj G X where
  smul := act
  one_smul := by
    rw [← cancel_epi (λ_ X).inv]
    refine Eq.trans ?_ (λ_ X).inv_hom_id.symm
    refine hj.hom_ext fun i => ?_
    refine Eq.trans ?_ ((h₁ i).trans (Category.comp_id _).symm)
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [Hom.one_def]
    · simp
  mul_smul := by
    refine ((hκ.tensorHom hκ).tensorHom hj).hom_ext fun p => ?_
    have := h₂ p.1.1 p.1.2 p.2 _ (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd _ _)
    rw [← Category.assoc]
    refine Eq.trans ?_ (this.trans ?_)
    · congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, Hom.mul_def]
        refine (congrArg (_ ≫ ·) (whiskerRight_fst _ _)).trans ?_
        rw [← Category.assoc]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [tensorHom_fst, Category.assoc, lift_fst]
        · simp only [tensorHom_fst_assoc, tensorHom_snd, Category.assoc, lift_snd]
      · simp
    · rw [← Category.assoc, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · rw [lift_snd, Category.assoc, Category.assoc]
        refine Eq.trans ?_ (congrArg (_ ≫ ·) (whiskerLeft_snd G act)).symm
        simp only [← Category.assoc]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [lift_fst, Category.assoc]
          refine Eq.trans ?_ (congrArg (_ ≫ ·) (associator_hom_snd_fst G G X)).symm
          simp only [tensorHom_fst_assoc, tensorHom_snd]
        · simp only [lift_snd, Category.assoc]
          refine Eq.trans ?_ (congrArg (_ ≫ ·) (associator_hom_snd_snd G G X)).symm
          simp only [tensorHom_snd]

end Action

end ComplementaryLemmas
