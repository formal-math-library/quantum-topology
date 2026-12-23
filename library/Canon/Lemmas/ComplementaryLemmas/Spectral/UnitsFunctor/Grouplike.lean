import Canon.Lemmas.ComplementaryLemmas.Quasicategory.HomotopyType
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProducts
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.ComplementaryLemmas.Spectral.UnitsFunctor.SpecialFunctor
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesCospans
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesLimits
import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence

/-!
# Grouplike commutative monoids of spaces

A functor from finite based sets to the homotopy category of spaces gives, for each object `Y`, the
functor of sets of maps from `Y` into its values.  A functor from finite based sets to spaces is a
commutative monoid object exactly when all these functors are special, and it is a group as soon as
the points of its first value are invertible.

## Main results

* `ComplementaryLemmas.SpecialFunctor.isSegalCommMonoid_iff`: commutative monoids in terms of sets of maps.
* `ComplementaryLemmas.SpecialFunctor.isSegalCommGroup_of_points`: groups in terms of points.
-/

universe w

open CategoryTheory Limits SSet Opposite MonoidalCategory CartesianMonoidalCategory Simplicial

noncomputable section

namespace ComplementaryLemmas.SpecialFunctor

/-- Every object of the homotopy category of spaces is the homotopy type of a Kan complex. -/
theorem exists_homotopyType_obj_eq (Y : hoFunctor.obj kanComplexNerve.{w}) :
    ∃ K, homotopyType.obj K = Y := by
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  obtain ⟨K, rfl⟩ := CoherentNerve.exists_eq_vertexOf y
  exact ⟨K, rfl⟩

/-- Two morphisms to the point are equal. -/
theorem subsingleton_hom_point (K : kanComplexNerve.KanCat.{w}) :
    Subsingleton (homotopyType.obj K ⟶ homotopyType.obj pointKan) := by
  refine ⟨fun f g => ?_⟩
  obtain ⟨f, rfl⟩ := exists_homotopyType_map_eq f
  obtain ⟨g, rfl⟩ := exists_homotopyType_map_eq g
  exact congrArg _ (ObjectProperty.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- A map of Kan complexes that is invertible in the homotopy category is a weak equivalence. -/
theorem isWeakEquivalence_of_isIso_homotopyType {K L : kanComplexNerve.KanCat.{w}} (f : K ⟶ L)
    [IsIso (homotopyType.map f)] : HigherCat.IsWeakEquivalence f.hom := by
  obtain ⟨g, hg⟩ := exists_homotopyType_map_eq (inv (homotopyType.map f))
  have h₁ : homotopyType.map (f ≫ g) = homotopyType.map (𝟙 K) := by
    rw [Functor.map_comp, hg, IsIso.hom_inv_id, homotopyType.map_id]
  have h₂ : homotopyType.map (g ≫ f) = homotopyType.map (𝟙 L) := by
    rw [Functor.map_comp, hg, IsIso.inv_hom_id, homotopyType.map_id]
  exact HigherCat.isWeakEquivalence_of_homotopyInverse f.hom g.hom
    (HigherCat.HomotopyClass.mk_eq_of_homotopy ((homotopyType_map_eq_iff _ _).1 h₁).some)
    (HigherCat.HomotopyClass.mk_eq_of_homotopy ((homotopyType_map_eq_iff _ _).1 h₂).some)

variable (S : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w})

/-- The sets of maps from an object into the values of a functor. -/
abbrev points (Y : hoFunctor.obj kanComplexNerve.{w}) : FinBasedSet.Skel ⥤ Type (w + 1) :=
  S ⋙ coyoneda.obj (op Y)

variable {S} (hS : ∀ Y, IsSpecial (points S Y))

/-- Composition keeps products. -/
theorem comp_mul {Y Y' : hoFunctor.obj kanComplexNerve.{w}} (h : Y' ⟶ Y)
    (a b : Y ⟶ S.obj (fin 1)) : h ≫ (hS Y).mul a b = (hS Y').mul (h ≫ a) (h ≫ b) :=
  (hS Y).app_mul (hS Y') (Functor.whiskerLeft S (coyoneda.map h.op)) a b

/-- The map `b ↦ (a, b)` is the fibre of the first projection. -/
theorem isPullback_lift_const {A B : SSet.{w}} (a : A _⦋0⦌) :
    IsPullback (lift (SSet.const a) (𝟙 B)) (stdSimplex.isTerminalObj₀.from B) (fst A B)
      (SSet.const (X := Δ[0]) a) := by
  refine ⟨⟨by rw [lift_fst, SSet.comp_const]⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd _ _)
    (fun s => ?_) (fun s => stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m h _ => ?_⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, SSet.comp_const, s.condition, SSet.comp_const]
    · rw [Category.assoc, lift_snd, Category.comp_id]
  · rw [← h, Category.assoc, lift_snd, Category.comp_id]

/-- **A map of products of Kan complexes over the first factor that is an equivalence on all fibres
has an inverse up to homotopy.** -/
theorem exists_inverse_of_fibres {A B : SSet.{w}} [KanComplex A] [KanComplex B] (m : A ⊗ B ⟶ B)
    (h : ∀ a : A _⦋0⦌, HigherCat.IsWeakEquivalence (lift (SSet.const a) (𝟙 B) ≫ m)) :
    ∃ g : A ⊗ B ⟶ A ⊗ B, g ≫ fst A B = fst A B ∧
      Nonempty (SSet.Homotopy (g ≫ m) (snd A B)) := by
  have := HigherCat.fibration_fst A B
  have hp := HigherCat.leftFibrations_of_fibration (fst A B)
  obtain ⟨g, hg, -, Ψ, hΨ₀, hΨ₁, -⟩ := leftFibrations.exists_inverse_over hp hp
    (lift (fst A B) m) (lift_fst _ _) fun a => by
      let e := (isPullback_lift_const (B := B) a).isoPullback
      have h₁ : e.hom ≫ pullback.map (fst A B) (SSet.const (X := Δ[0]) a) (fst A B) (SSet.const a)
          (lift (fst A B) m) (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (lift_fst _ _).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) =
          (lift (SSet.const a) (𝟙 B) ≫ m) ≫ e.hom := by
        refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        simp only [Category.assoc, pullback.lift_fst, e, IsPullback.isoPullback_hom_fst,
          IsPullback.isoPullback_hom_fst_assoc, comp_lift, lift_fst, SSet.comp_const,
          Category.comp_id]
      refine (HigherCat.isWeakEquivalence_of_isIso e.hom).of_comp_left ?_
      rw [h₁]
      exact (h a).comp (HigherCat.isWeakEquivalence_of_isIso e.hom)
  exact ⟨g, hg, KanHomotopy.homotopy_symm ⟨
    { h := Ψ ≫ snd A B
      h₀ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd A B) hΨ₀).trans
        (Category.id_comp _))
      h₁ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd A B) hΨ₁).trans
        ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) (lift_snd _ _))))
      rel := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) }⟩⟩

/-- Composition keeps the unit. -/
theorem comp_one {Y Y' : hoFunctor.obj kanComplexNerve.{w}} (h : Y' ⟶ Y) :
    h ≫ (hS Y).one = (hS Y').one :=
  (hS Y).app_one (hS Y') (Functor.whiskerLeft S (coyoneda.map h.op))

include hS in
/-- **If all points are invertible, all maps are.** -/
theorem isInvertible_of_points
    (h : ∀ x : homotopyType.obj pointKan ⟶ S.obj (fin 1), IsInvertible (points S _) x)
    {Y : hoFunctor.obj kanComplexNerve.{w}} (f : Y ⟶ S.obj (fin 1)) :
    IsInvertible (points S Y) f := by
  let : ∀ Y : hoFunctor.obj kanComplexNerve.{w}, CommMonoid (Y ⟶ S.obj (fin 1)) :=
    fun Y => (hS Y).commMonoid
  obtain ⟨A, hA⟩ := exists_homotopyType_obj_eq (S.obj (fin 1))
  let e : homotopyType.obj A ≅ S.obj (fin 1) := eqToIso hA
  suffices IsInvertible (points S _) e.hom by
    have h := this.app (Functor.whiskerLeft S (coyoneda.map (f ≫ e.inv).op))
    change IsInvertible (points S Y) ((f ≫ e.inv) ≫ e.hom) at h
    rwa [Category.assoc, e.inv_hom_id, Category.comp_id] at h
  have : KanComplex A.obj := A.property
  let AA : kanComplexNerve.KanCat.{w} := ⟨A.obj ⊗ A.obj, HigherCat.kanComplex_tensor _ _⟩
  let π₁ : AA ⟶ A := ObjectProperty.homMk (fst A.obj A.obj)
  let π₂ : AA ⟶ A := ObjectProperty.homMk (snd A.obj A.obj)
  obtain ⟨m, hm⟩ := exists_homotopyType_map_eq
    ((hS _).mul (homotopyType.map π₁ ≫ e.hom) (homotopyType.map π₂ ≫ e.hom) ≫ e.inv)
  rw [Iso.eq_comp_inv] at hm
  let t : A ⟶ pointKan := ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from A.obj)
  have hc (x : A.obj _⦋0⦌) : (ObjectProperty.homMk (SSet.const x) : A ⟶ A) = t ≫ pointMap x :=
    ObjectProperty.hom_ext _ (by
      change SSet.const x = stdSimplex.isTerminalObj₀.from A.obj ≫ yonedaEquiv.symm x
      rw [yonedaEquiv_symm_zero, SSet.comp_const])
  have hT (f : homotopyType.obj A ⟶ homotopyType.obj A) :
      f ≫ homotopyType.map t = homotopyType.map t := (subsingleton_hom_point A).elim _ _
  have key (x : A.obj _⦋0⦌) :
      HigherCat.IsWeakEquivalence (lift (SSet.const x) (𝟙 A.obj) ≫ m.hom) := by
    let u := homotopyType.map (pointMap x) ≫ e.hom
    obtain ⟨v, hv⟩ := ((hS _).isInvertible_iff_exists _).1 (h u)
    let i : A ⟶ AA := ObjectProperty.homMk (lift (SSet.const x) (𝟙 A.obj))
    let T := homotopyType.map t
    have huv (w : homotopyType.obj A ⟶ S.obj (fin 1)) :
        (hS _).mul (T ≫ u) ((hS _).mul (T ≫ v) w) = w := by
      refine (mul_assoc (T ≫ u) (T ≫ v) w).symm.trans
        (Eq.trans (congrArg (fun z => (hS _).mul z w) ?_) (one_mul w))
      exact (comp_mul hS T u v).symm.trans ((congrArg (T ≫ ·) hv).trans (comp_one hS T))
    have hvu (w : homotopyType.obj A ⟶ S.obj (fin 1)) :
        (hS _).mul (T ≫ v) ((hS _).mul (T ≫ u) w) = w :=
      (mul_left_comm (T ≫ v) (T ≫ u) w).trans (huv w)
    have hi : homotopyType.map (i ≫ m) ≫ e.hom = (hS _).mul (T ≫ u) e.hom := by
      have h₁ : i ≫ π₁ = t ≫ pointMap x := (ObjectProperty.hom_ext _ (lift_fst _ _)).trans (hc x)
      have h₂ : i ≫ π₂ = 𝟙 A := ObjectProperty.hom_ext _ (lift_snd _ _)
      rw [Functor.map_comp, Category.assoc, hm, comp_mul, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, ← Functor.map_comp, h₁, h₂, homotopyType.map_id, Category.id_comp,
        Functor.map_comp, Category.assoc]
    have : IsIso (homotopyType.map (i ≫ m)) := by
      refine ⟨(hS _).mul (T ≫ v) e.hom ≫ e.inv, ?_, ?_⟩ <;> rw [← cancel_mono e.hom]
      · rw [Category.assoc, Category.assoc, e.inv_hom_id, Category.comp_id, comp_mul, hi,
          ← Category.assoc, hT, hvu, Category.id_comp]
      · rw [Category.assoc, hi, comp_mul, ← Category.assoc, hT, Category.assoc, e.inv_hom_id,
          Category.comp_id, huv, Category.id_comp]
    exact isWeakEquivalence_of_isIso_homotopyType (i ≫ m)
  obtain ⟨g, hg, ⟨H⟩⟩ := exists_inverse_of_fibres m.hom key
  obtain ⟨x, hx⟩ := exists_homotopyType_map_pointMap_eq ((hS _).one ≫ e.inv)
  rw [Iso.eq_comp_inv] at hx
  let l : A ⟶ AA := ObjectProperty.homMk (lift (𝟙 A.obj) (SSet.const x))
  let g' : AA ⟶ AA := ObjectProperty.homMk g
  have h₁ : (l ≫ g') ≫ π₁ = 𝟙 A := ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans
    ((congrArg (lift (𝟙 A.obj) (SSet.const x) ≫ ·) hg).trans (lift_fst _ _)))
  have h₂ : homotopyType.map (g' ≫ m) = homotopyType.map π₂ := (homotopyType_map_eq_iff _ _).2 ⟨H⟩
  have h₃ : l ≫ π₂ = t ≫ pointMap x := (ObjectProperty.hom_ext _ (lift_snd _ _)).trans (hc x)
  refine ((hS _).isInvertible_iff_exists _).2 ⟨homotopyType.map ((l ≫ g') ≫ π₂) ≫ e.hom, ?_⟩
  have h₄ := comp_mul hS (homotopyType.map (l ≫ g')) (homotopyType.map π₁ ≫ e.hom)
    (homotopyType.map π₂ ≫ e.hom)
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h₁,
    homotopyType.map_id, Category.id_comp] at h₄
  rw [← h₄, ← hm, ← Category.assoc, ← Functor.map_comp, Category.assoc, Functor.map_comp, h₂,
    ← Functor.map_comp, h₃, Functor.map_comp, Category.assoc, hx, comp_one]

section Spaces

open InfinityCat InfinityCat.DiscreteDiagram

/-- **Products in the homotopy category of spaces are products of spaces.** -/
theorem isProductCone_of_isLimit_spaces {ι : Type}
    {F : Discrete ι ⥤ hoFunctor.obj kanComplexNerve.{w}} (c : Cone F) :
    Nonempty (IsLimit c) → IsProductCone c := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  refine cone_induction (motive := fun c => Nonempty (IsLimit c) → IsProductCone c)
    (fun {x a} e hc => ?_) c
  obtain ⟨h, h₀, h₁, hh⟩ := exists_cone fun s : ULift.{w + 1} ι => e s.down
  obtain ⟨k, y, k₁, k₀, hk⟩ :=
    FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_of_cospans
      FoundationalLemmas.SigmaInfinity.exists_isFinalCone_spaces_cospan
      (sset (ULift.{w + 1} ι)) (fun _ => inferInstanceAs (Small.{w} (ULift.{w + 1} ι)))
      (hom fun s => a s.down)
  refine (isProductCone_edgeFan_iff_isFinalCone h₀ h₁ hh).2
    (isFinalCone_of_isHomotopyProduct hh (fun z => ?_) k₁ k₀ hk)
  exact (EquivLike.comp_bijective (fun v (s : ULift.{w + 1} ι) =>
    v ≫ Truncated.HomotopyCategory.homMk (e s.down).toTruncated)
      (Equiv.piCongrLeft' _ Equiv.ulift)).1
        ((nonempty_isLimit_iff_bijective _).1 hc (Truncated.HomotopyCategory.mk z))

variable (M : nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⟶ kanComplexNerve.{w})

/-- A functor from finite based sets to spaces is a commutative monoid object exactly when the sets
of maps into it are special functors. -/
theorem isSegalCommMonoid_iff :
    IsSegalCommMonoid M ↔ ∀ Y, IsSpecial (points (segalDiagram M) Y) := by
  have key (n : ℕ) : IsProductCone ((segalDiagram M).mapCone (Fan.mk (fin n) (FinBasedSet.rho n))) ↔
      Nonempty (IsLimit ((segalDiagram M).mapCone (Fan.mk (fin n) (FinBasedSet.rho n)))) :=
    ⟨NerveProducts.nonempty_isLimit_of_isProductCone, isProductCone_of_isLimit_spaces _⟩
  exact ⟨fun h Y n => (nonempty_isLimit_iff_bijective _).1 ((key n).1 (h n)) Y,
    fun h n => (key n).2 ((nonempty_isLimit_iff_bijective _).2 fun Y => h Y n)⟩

variable {M}

/-- **A commutative monoid object of spaces is a group as soon as its points are invertible.** -/
theorem isSegalCommGroup_of_points (hM : IsSegalCommMonoid M)
    (h : ∀ x : homotopyType.obj pointKan ⟶ (segalDiagram M).obj (fin 1),
      IsInvertible (points (segalDiagram M) _) x) : IsSegalCommGroup M := by
  have hS := (isSegalCommMonoid_iff M).1 hM
  refine ⟨hM, ?_⟩
  have key (Y) := (hS Y).bijective_fold fun f => isInvertible_of_points hS h f
  choose l hl using fun s : BinaryFan ((segalDiagram M).obj (fin 1))
    ((segalDiagram M).obj (fin 1)) => (key s.pt).2 (s.fst, s.snd)
  exact ⟨BinaryFan.isLimitMk l (fun s => congrArg Prod.fst (hl s))
    (fun s => congrArg Prod.snd (hl s)) fun s m h₁ h₂ =>
      (key s.pt).1 ((Prod.ext h₁ h₂).trans (hl s).symm)⟩

/-- In a group all maps are invertible. -/
theorem isInvertible_of_isSegalCommGroup (hM : IsSegalCommGroup M)
    {Y : hoFunctor.obj kanComplexNerve.{w}} (f : Y ⟶ (segalDiagram M).obj (fin 1)) :
    IsInvertible (points (segalDiagram M) Y) f := by
  have hS := (isSegalCommMonoid_iff M).1 hM.1 Y
  obtain ⟨z, h₀, h₁⟩ := BinaryFan.IsLimit.lift' hM.2.some f hS.one
  exact ⟨z, h₀, h₁.trans (hS.map_char_empty z).symm⟩

end Spaces

end ComplementaryLemmas.SpecialFunctor
