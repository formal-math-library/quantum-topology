import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.CircleTheory
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.FreeGroupoid
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.UnipotentMonodromy

/-!
# Local systems on the circle site

On the circle site the derived categories of functors on the free groupoids of the categories of
points form a sheaf theory, the derived categories of local systems. A local system of rank one on
the multiplicative group whose monodromy is not one does not lie in every thick subcategory that
contains the objects pulled back along a functor that takes an edge to an initial object, such as
the quotient map of the group by its translations.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData

universe v w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

/-- The free groupoid of the category of points of a presheaf of categories. -/
def freePoints (C : Type v) [SmallCategory C] : (Cᵒᵖ ⥤ Cat.{v, v}) ⥤ Cat.{v, v} :=
  allPoints C ⋙ Grpd.free ⋙ Grpd.forgetToCat

instance (C : Type v) [SmallCategory C] (X : Cᵒᵖ ⥤ Cat.{v, v}) :
    IsGroupoid ((freePoints C).obj X) :=
  inferInstanceAs (IsGroupoid (FreeGroupoid ((allPoints C).obj X)))

/-- The free groupoid of the points of an open subsheaf on the circle site is a full subcategory. -/
lemma full_faithful_inclusion_freePoints {F : WalkingCospanᵒᵖ ⥤ Type} {U : Subfunctor F}
    (hU : circleSite.IsOpenSubfunctor U) :
    (inclusion (freePoints _) U).Full ∧ (inclusion (freePoints _) U).Faithful :=
  have := full_allPoints_ι U
  have := faithful_allPoints_map (Functor.whiskerRight U.ι typeToCat)
  ⟨full_freeGroupoid_map (φ := inclusion (allPoints _) U) (essImage_allPoints_ι_of_hom U)
    (essImage_of_isOpenSubfunctor hU), faithful_freeGroupoid_map (φ := inclusion (allPoints _) U)
      (essImage_allPoints_ι_of_hom U) (essImage_of_isOpenSubfunctor hU)⟩

/-- The derived categories of local systems, as a sheaf theory on the circle site. -/
def localSystemTheory (k : Type) [Field k]
    [∀ X : Cat.{0, 0}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{0} k)] :
    circleSite.SheafTheory (isoSmoothness _) fun X => Sheaves k ((freePoints _).obj X) :=
  theory k circleSite _ (freePoints _)
    (fun _ hU =>
      have h := full_faithful_inclusion_freePoints hU
      have := h.1
      have := h.2
      ⟨h, preservesFiniteLimits_lan k _ fun f => ⟨_, ⟨asIso f⟩⟩⟩)
    fun p O hO hg _ =>
      have h := full_faithful_inclusion_freePoints hO
      have := h.1
      have := h.2
      have := preservesFiniteLimits_lan k (inclusion (freePoints _) O) fun f => ⟨_, ⟨asIso f⟩⟩
      have := isEquivalence_allPoints_map _ fun T t => (hg.2 T t).2.2
      have : ((freePoints _).map
          (Functor.whiskerRight O.ι typeToCat ≫ p)).toFunctor.IsEquivalence :=
        isEquivalence_freeGroupoid_map ((allPoints _).map _).toFunctor
      ⟨componentAdj k (inclusion (freePoints _) O) (fun f => ⟨_, ⟨asIso f⟩⟩)
        (fun f => ⟨_, ⟨(asIso f).symm⟩⟩) ((freePoints _).map p).toFunctor _ (compIso _ _ p _ rfl)⟩

section Character

variable {k : Type} [Field k] (a : kˣ)

open Classical in
/-- The multiplicative cocycle on the circle with value `a` on one edge, at one of its vertices. -/
def edgeWeight (x y : circle) : kˣ :=
  if twist k x y = 0 then 1 else a

/-- The functor on the circle given by the multiplicative cocycle. -/
def circleWeight : circle ⥤ SingleObj kˣ where
  obj _ := SingleObj.star _
  map {x y} _ := edgeWeight a x y
  map_id x := if_pos (twist_self k x)
  map_comp {x y z} f g := by
    rw [SingleObj.comp_as_mul]
    obtain rfl | ⟨-, i, hi⟩ := eq_or_of_hom f
    · rw [edgeWeight, edgeWeight, if_pos (twist_self k x)]
      exact (mul_one (M := kˣ) _).symm
    · obtain rfl | ⟨hy, -⟩ := eq_or_of_hom g
      · rw [edgeWeight, edgeWeight, if_pos (twist_self k y)]
        exact (one_mul (M := kˣ) _).symm
      · exact nomatch hi.symm.trans hy

/-- The standard representation of the units of a field. -/
def standardCharacter (k : Type) [Field k] : SingleObj kˣ ⥤ ModuleCat.{0} k :=
  SingleObj.functor (X := ModuleCat.of k k)
    { toFun u := ModuleCat.ofHom (LinearMap.mulLeft k u.1)
      map_one' := ModuleCat.hom_ext (LinearMap.ext one_mul)
      map_mul' u v := ModuleCat.hom_ext (LinearMap.ext (mul_assoc u.1 v.1)) }

/-- The local system of rank one on the circle with monodromy `a`. -/
def circleCharacter : (freePoints _).obj (multiplicativeGroup circleSite ⋙ typeToCat) ⥤
    ModuleCat.{0} k :=
  FreeGroupoid.lift (circleWeight a) ⋙ standardCharacter k

/-- Two edges of the circle with a common vertex are joined by an arrow of the free groupoid. -/
lemma exists_map_eq_of_vertex {X : WalkingCospan} (f : X ⟶ none)
    {s t : (multiplicativeGroup circleSite).obj (op none)}
    (h : (multiplicativeGroup circleSite).map f.op s =
      (multiplicativeGroup circleSite).map f.op t) :
    ∃ γ : FreeGroupoid.mk (edge s) ⟶ FreeGroupoid.mk (edge t),
      (FreeGroupoid.lift (circleWeight a)).map γ =
        (edgeWeight a (edge t) (pointOf ((multiplicativeGroup circleSite).map f.op s)))⁻¹ *
          edgeWeight a (edge s) (pointOf ((multiplicativeGroup circleSite).map f.op s)) := by
  let G := FreeGroupoid.lift (circleWeight a)
  let q := pointMap (x := t) f.op h.symm
  let γ := FreeGroupoid.homMk (pointMap (x := s) f.op rfl) ≫ inv (FreeGroupoid.homMk q)
  have h₁ : γ ≫ FreeGroupoid.homMk q = FreeGroupoid.homMk (pointMap f.op rfl) := by simp [γ]
  have h₂ := (G.map_comp γ (FreeGroupoid.homMk q)).symm.trans (congrArg G.map h₁)
  rw [FreeGroupoid.lift_map_homMk, FreeGroupoid.lift_map_homMk] at h₂
  exact ⟨γ, eq_inv_mul_of_mul_eq (G := kˣ) h₂⟩

/-- Two edges of the circle with a common vertex on the right are joined by an arrow on which the
cocycle is trivial. -/
lemma exists_map_eq_right {s t : (ZMod 3 × ZMod 3)ˣ} (h : s.1.2 = t.1.2) :
    ∃ γ : FreeGroupoid.mk (edge s) ⟶ FreeGroupoid.mk (edge t),
      (FreeGroupoid.lift (circleWeight a)).map γ = (1 : kˣ) := by
  obtain ⟨γ, hγ⟩ := exists_map_eq_of_vertex a WalkingCospan.Hom.inr (s := s) (t := t) (Units.ext h)
  refine ⟨γ, hγ.trans ?_⟩
  have h₁ (r) : edgeWeight a (edge r) (pointOf ((multiplicativeGroup circleSite).map
    (WalkingCospan.Hom.inr).op s)) = 1 := if_pos (zero_mul _)
  rw [h₁, h₁, inv_one, mul_one]

/-- Two edges of the circle with a common vertex on the left are joined by an arrow on which the
cocycle takes the value `a` if the arrow begins at `-1`, and `1` if neither end is `-1`. -/
lemma exists_map_eq_left {s t : (ZMod 3 × ZMod 3)ˣ} (h : s.1.1 = t.1.1) (ht : t ≠ -1) :
    ∃ γ : FreeGroupoid.mk (edge s) ⟶ FreeGroupoid.mk (edge t),
      (FreeGroupoid.lift (circleWeight a)).map γ = (if s = -1 then a else 1 : kˣ) := by
  obtain ⟨γ, hγ⟩ := exists_map_eq_of_vertex a WalkingCospan.Hom.inl (s := s) (t := t) (Units.ext h)
  refine ⟨γ, hγ.trans ?_⟩
  have h₁ (r) : edgeWeight a (edge r) (pointOf ((multiplicativeGroup circleSite).map
      (WalkingCospan.Hom.inl).op s)) = if r = -1 then a else 1 := by
    split_ifs with hr
    · exact if_neg fun h => one_ne_zero ((if_pos hr).symm.trans ((one_mul _).symm.trans h))
    · exact if_pos ((one_mul _).trans (if_neg hr))
  rw [h₁, h₁, if_neg ht, inv_one, one_mul]

/-- The monodromy of the edgeWeight around the circle is `a`. -/
lemma exists_loop : ∃ γ : FreeGroupoid.mk (edge 1) ⟶ FreeGroupoid.mk (edge 1),
    (FreeGroupoid.lift (circleWeight a)).map γ = a := by
  let b : (ZMod 3 × ZMod 3)ˣ := ⟨(1, -1), (1, -1), by decide, by decide⟩
  obtain ⟨γ₁, h₁⟩ := exists_map_eq_left a (s := 1) (t := b) rfl (by decide)
  obtain ⟨γ₂, h₂⟩ := exists_map_eq_right a (s := b) (t := -1) rfl
  obtain ⟨γ₃, h₃⟩ := exists_map_eq_left a (s := -1) (t := -b) rfl (by decide)
  obtain ⟨γ₄, h₄⟩ := exists_map_eq_right a (s := -b) (t := 1) (by decide)
  refine ⟨γ₁ ≫ γ₂ ≫ γ₃ ≫ γ₄, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, h₁, h₂, h₃, h₄, if_neg (by decide),
    if_pos rfl]
  exact (by simp : 1 * a * 1 * 1 = a)

end Character

variable (k : Type) [Field k] [∀ X : Cat.{0, 0}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{0} k)]

/-- A local system of rank one on the circle whose monodromy is not one does not lie in every thick
subcategory that contains the local systems pulled back along a functor, if the functor takes an
edge to an initial object. -/
theorem exists_isThick_not_circleCharacter {Y : Cat.{0, 0}} {q : circle ⥤ Y}
    (hq : IsInitial (q.obj (edge 1))) {a : kˣ} (ha : a ≠ 1) :
    ∃ Q : ObjectProperty (Sheaves k ((freePoints _).obj
      (multiplicativeGroup circleSite ⋙ typeToCat))), Q.IsThick ∧
        (restrict k (Y := Cat.of (FreeGroupoid Y)) (FreeGroupoid.map q)).essImage ≤ Q ∧
          ¬ Q ((DerivedCategory.singleFunctor _ 0).obj (circleCharacter a)) := by
  obtain ⟨γ, hγ⟩ := exists_loop a
  have hQ := isThick_unipotentMonodromy k
    (X := (freePoints _).obj (multiplicativeGroup circleSite ⋙ typeToCat)) γ
  refine ⟨unipotentMonodromy k γ, hQ, ?_, fun h => ?_⟩
  · rintro M ⟨N, ⟨e⟩⟩
    exact ObjectProperty.prop_of_iso _ e (unipotentMonodromy_restrict k
      (Y := Cat.of (FreeGroupoid Y)) _ (eq_id_of_isInitial hq ((FreeGroupoid.map q).map γ)) N)
  · obtain ⟨n, hn⟩ := exists_pow_of_unipotentMonodromy h
    have h₁ : (LinearMap.mulLeft k a.1 - 1) ^ n = 0 :=
      (congrArg (fun u => (((standardCharacter k).map u).hom - 1) ^ n) hγ).symm.trans hn
    have h₂ : LinearMap.mulLeft k a.1 - 1 = LinearMap.mulLeft k (a.1 - 1) := by ext; simp
    rw [h₂, LinearMap.pow_mulLeft] at h₁
    exact ha (Units.ext (sub_eq_zero.1 (eq_zero_of_pow_eq_zero
      ((mul_one _).symm.trans (LinearMap.congr_fun h₁ (1 : k))))))

end ComplementaryLemmas.DerivedFunctors
