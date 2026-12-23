import Canon.Lemmas.CategoryTheory.Triangulated.CompactGluing
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.CategoryTheory.Triangulated.LocalReflector
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Compact generators from a finite family of localisations

Let finitely many localisations `l i ⊣ r i` of a triangulated category with coproducts jointly
detect zero objects, each preserving what the others kill, with right adjoints preserving
coproducts. If each target has compact generators and, for each `i` and each set of the others,
the objects of the `i`-th target killed by them have compact generators, then the category has
compact generators. This is the theorem of Neeman and of Bondal and Van den Bergh for a finite
affine cover, stated without the categories of sheaves on unions of opens.

## Main results

* `CategoryTheory.Triangulated.exists_compact_generators_of_family`: the theorem.
-/

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Triangulated

open Category Limits Pretriangulated CompactThick
open scoped ZeroObject

variable {T : Type u₁} [Category.{v₁} T] [Preadditive T] [HasShift T ℤ] [HasZeroObject T]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  {ι : Type*} {B : ι → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, HasShift (B i) ℤ] [∀ i, HasZeroObject (B i)]
  [∀ i, ∀ n : ℤ, (shiftFunctor (B i) n).Additive] [∀ i, Pretriangulated (B i)]
  (l : ∀ i, T ⥤ B i) [∀ i, (l i).CommShift ℤ] [∀ i, (l i).IsTriangulated]

/-- The objects killed by `l i`. -/
def localisationKernel (i : ι) : ObjectProperty T := fun M => IsZero ((l i).obj M)

instance (i : ι) : (localisationKernel l i).IsClosedUnderIsomorphisms :=
  ⟨fun e h => IsZero.of_iso h ((l i).mapIso e).symm⟩

instance (i : ι) : (localisationKernel l i).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, (l i).map_isZero (isZero_zero _)⟩
  isStableUnderShiftBy n := ⟨fun M hM =>
    ((shiftFunctor (B i) n).map_isZero hM).of_iso (((l i).commShiftIso n).app M)⟩
  toIsTriangulatedClosed₂ := .mk' fun _ hT h₁ h₃ =>
    Triangle.isZero₂_of_isZero₁₃ _ ((l i).map_distinguished _ hT) h₁ h₃

variable {l} {r : ∀ i, B i ⥤ T} (adj : ∀ i, l i ⊣ r i) [∀ i, (r i).CommShift ℤ]
  [∀ i, (r i).IsTriangulated] [∀ i, (r i).Full] [∀ i, (r i).Faithful]

include adj in
omit [∀ i, (l i).IsTriangulated] [∀ i, (r i).IsTriangulated] [∀ i, (r i).Full]
  [∀ i, (r i).Faithful] [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] [∀ i, Pretriangulated (B i)] [∀ i, (l i).CommShift ℤ]
  [∀ i, (r i).CommShift ℤ] in
/-- An object pushed forward from `B i` is local for `l i`. -/
lemma rightOrthogonal_localisationKernel_obj (i : ι) (b : B i) :
    (localisationKernel l i).rightOrthogonal ((r i).obj b) := fun _ _ hk =>
  ((adj i).homEquiv _ _).symm.injective (hk.eq_of_src _ _)

include adj in
omit [∀ i, (r i).IsTriangulated] in
lemma hasLocalTriangles_localisationKernel (i : ι) :
    HasLocalTriangles (localisationKernel l i) := fun M => by
  obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ ((adj i).unit.app M)
  exact ⟨F, _, a, _, δ, hT,
    (Triangle.isZero₁_iff_isIso₂ _ ((l i).map_distinguished _ hT)).2
      (inferInstanceAs (IsIso ((l i).map ((adj i).unit.app M)))),
    rightOrthogonal_localisationKernel_obj adj i _⟩

include adj in
omit [∀ i, (r i).IsTriangulated] in
/-- The unit is invertible at the local objects. -/
lemma isIso_unit_of_rightOrthogonal {i : ι} {M : T}
    (hM : (localisationKernel l i).rightOrthogonal M) : IsIso ((adj i).unit.app M) := by
  obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ ((adj i).unit.app M)
  have hF : localisationKernel l i F :=
    (Triangle.isZero₁_iff_isIso₂ _ ((l i).map_distinguished _ hT)).2
      (inferInstanceAs (IsIso ((l i).map ((adj i).unit.app M))))
  refine (Triangle.isZero₁_iff_isIso₂ _ hT).1 ((IsZero.iff_id_eq_zero _).2 ?_)
  exact (localisationKernel l i).rightOrthogonal.ext_of_isTriangulatedClosed₁ _ hT hM
    (rightOrthogonal_localisationKernel_obj adj i _) (𝟙 F) hF

variable (hcomm : ∀ i j M, IsZero ((l j).obj M) → IsZero ((l j).obj ((r i).obj ((l i).obj M))))

include adj hcomm in
omit [∀ i, (r i).IsTriangulated] in
lemma preservesKernel_localisationKernel (i j : ι) :
    PreservesKernel (localisationKernel l i) (localisationKernel l j) := .of_exists fun M hM => by
  obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ ((adj i).unit.app M)
  exact ⟨F, _, a, _, δ, hT,
    (Triangle.isZero₁_iff_isIso₂ _ ((l i).map_distinguished _ hT)).2
      (inferInstanceAs (IsIso ((l i).map ((adj i).unit.app M)))),
    rightOrthogonal_localisationKernel_obj adj i _, hcomm i j M hM⟩

variable [HasCoproducts.{w} T] [∀ i, HasCoproducts.{w} (B i)]
  [∀ i, ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (r i)]

include adj in
omit [HasCoproducts.{w} T] [∀ i, (r i).IsTriangulated] in
lemma isClosedUnderColimitsOfShape_localisationKernel (i : ι) (J : Type w) :
    (localisationKernel l i).rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J) := by
  refine ⟨fun W ⟨p⟩ => ?_⟩
  have : ∀ j, IsIso ((adj i).unit.app (p.diag.obj j)) := fun j =>
    isIso_unit_of_rightOrthogonal adj (p.prop_diag_obj j)
  let e : Discrete.functor (fun j => (l i).obj (p.diag.obj ⟨j⟩)) ⋙ r i ≅ p.diag :=
    Discrete.natIso fun j => (asIso ((adj i).unit.app (p.diag.obj j))).symm
  exact ObjectProperty.prop_of_iso _
    ((isColimitOfPreserves (r i) (colimit.isColimit _)).coconePointsIsoOfNatIso p.isColimit e)
    (rightOrthogonal_localisationKernel_obj adj i _)

variable [IsTriangulated T] [∀ i, IsTriangulated (B i)] [∀ i, LocallySmall.{w} (B i)]
  (hgen : ∀ i, ∃ (γ : Type w) (G : γ → B i), (∀ a, factorsFiniteSums.{w} (B i) (G a)) ∧
    ∀ b : B i, (∀ (a : γ) (n : ℤ) (f : (G a)⟦n⟧ ⟶ b), f = 0) → IsZero b)
  (hker : ∀ (i : ι) (s : Finset ι), ∃ (κ : Type w) (Q : κ → B i),
    (∀ a, factorsFiniteSums.{w} (B i) (Q a)) ∧
    (∀ a, ∀ j ∈ s, IsZero ((l j).obj ((r i).obj (Q a)))) ∧
    ∀ b : B i, (∀ j ∈ s, IsZero ((l j).obj ((r i).obj b))) →
      (∀ (a : κ) (n : ℤ) (f : (Q a)⟦n⟧ ⟶ b), f = 0) → IsZero b)

include adj hcomm hgen hker in
/-- The objects local for a finite set of the localisations have compact generators. -/
theorem exists_compact_generators_local (s : Finset ι) :
    ∃ (β : Type w) (E : β → (kernelOn (localisationKernel l) s).rightOrthogonal.FullSubcategory),
      (∀ a, factorsFiniteSums.{w} _ (E a)) ∧
        ∀ X, (∀ (a : β) (n : ℤ) (f : (E a)⟦n⟧ ⟶ X), f = 0) → IsZero X := by
  classical
  let K := localisationKernel l
  have hK := hasLocalTriangles_localisationKernel adj
  have hKK := preservesKernel_localisationKernel adj hcomm
  have := isClosedUnderColimitsOfShape_localisationKernel.{w} adj
  have hcl := fun t => isClosedUnderColimitsOfShape_kernelOn.{w} K hK hKK t
  induction s using Finset.induction with
  | empty =>
    refine ⟨PEmpty, fun a => a.elim, fun a => a.elim, fun X _ => (IsZero.iff_id_eq_zero _).2 ?_⟩
    exact ObjectProperty.hom_ext _ (X.property (𝟙 _) fun _ hi => absurd hi (by simp))
  | insert i s _ ih =>
    obtain ⟨β, E, hE, hEgen⟩ := ih
    obtain ⟨γ, G, hG, hGgen⟩ := hgen i
    obtain ⟨κ, Q, hQ, hQker, hQgen⟩ := hker i s
    have : ∀ t (J : Type w),
        (kernelOn K t).rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J) := fun t J => hcl t J
    let PT := (kernelOn K (insert i s)).rightOrthogonal
    let PA := (kernelOn K s).rightOrthogonal
    have hle : PA ≤ PT := fun M hM X f hX => hM f fun j hj => hX j (Finset.mem_insert_of_mem hj)
    have hr : ∀ b, PT ((r i).obj b) := fun b X f hX =>
      rightOrthogonal_localisationKernel_obj adj i b f (hX i (Finset.mem_insert_self i s))
    -- the restriction to the smaller union
    obtain ⟨L, adjL, hL⟩ := (hasLocalTriangles_kernelOn K hK hKK s).exists_reflector
    let := adjL.leftAdjointCommShift ℤ
    have := adjL.commShift_of_rightAdjoint ℤ
    have := adjL.isTriangulated_leftAdjoint
    let RY : PA.FullSubcategory ⥤ PT.FullSubcategory := PT.lift PA.ι fun X => hle _ X.property
    let adjY : PT.ι ⋙ L ⊣ RY := adjL.restrictFullyFaithful PT.fullyFaithfulι
      (Functor.FullyFaithful.id _) (Functor.rightUnitor _).symm
      (Functor.leftUnitor _ ≪≫ (PT.liftCompιIso _ _).symm)
    -- the restriction to the affine open
    let RU : B i ⥤ PT.FullSubcategory := PT.lift (r i) hr
    let adjU : PT.ι ⋙ l i ⊣ RU := (adj i).restrictFullyFaithful PT.fullyFaithfulι
      (Functor.FullyFaithful.id _) (Functor.rightUnitor _).symm
      (Functor.leftUnitor _ ≪≫ (PT.liftCompιIso _ _).symm)
    have hRY : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) RY := fun J =>
      have : PreservesColimitsOfShape (Discrete J) (RY ⋙ PT.ι) :=
        preservesColimitsOfShape_of_natIso (PT.liftCompιIso _ _).symm
      preservesColimitsOfShape_of_reflects_of_preserves RY PT.ι
    have hRU : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) RU := fun J =>
      have : PreservesColimitsOfShape (Discrete J) (RU ⋙ PT.ι) :=
        preservesColimitsOfShape_of_natIso (PT.liftCompιIso _ _).symm
      preservesColimitsOfShape_of_reflects_of_preserves RU PT.ι
    -- an object killed by the first restriction comes from the affine open
    have hY : ∀ X, IsZero ((PT.ι ⋙ L).obj X) → IsIso (adjU.unit.app X) := fun X hX => by
      have hX' : (localisationKernel l i).rightOrthogonal X.obj :=
        rightOrthogonal_of_inf (hK i) (preservesKernel_kernelOn K (hKK i) s) ((hL _).1 hX)
          (by rw [← kernelOn_insert]; exact X.property)
      have := isIso_unit_of_rightOrthogonal adj hX'
      suffices IsIso (PT.ι.map (adjU.unit.app X)) from isIso_of_reflects_iso _ PT.ι
      rw [Adjunction.map_restrictFullyFaithful_unit_app]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ this inferInstance
    -- the restriction from the affine open to the intersection
    let K' : ObjectProperty (B i) := (kernelOn K s).inverseImage (r i)
    have hK' : ∀ b : B i, K'.rightOrthogonal b ↔ PA ((r i).obj b) := fun b => by
      refine ⟨fun hb X f hX => ((adj i).homEquiv _ _).symm.injective ?_, fun hb X f hX =>
        (r i).map_injective ((hb ((r i).map f) hX).trans ((r i).map_zero _ _).symm)⟩
      have hX' : K' ((l i).obj X) := fun j hj => hcomm i j X (hX j hj)
      exact (hb (((adj i).homEquiv _ _).symm f) hX').trans
        (hb (((adj i).homEquiv _ _).symm 0) hX').symm
    have hlocal : ∀ x : T, PA x → PA ((r i).obj ((l i).obj x)) := fun x hx => by
      obtain ⟨F, a, δ, hT⟩ := distinguished_cocone_triangle₁ ((adj i).unit.app x)
      exact rightOrthogonal_obj₃ (Q := kernelOn K s) (hasLocalTriangles_kernelOn K hK hKK s)
        (preservesKernel_of_kernelOn K hK hKK s i) hT
        ((Triangle.isZero₁_iff_isIso₂ _ ((l i).map_distinguished _ hT)).2
          (inferInstanceAs (IsIso ((l i).map ((adj i).unit.app x)))))
        (rightOrthogonal_localisationKernel_obj adj i _) hx
    have hS : HasLocalTriangles K' := fun b => by
      obtain ⟨k, n, f, g, h, hT, hk, hn⟩ := hasLocalTriangles_kernelOn K hK hKK s ((r i).obj b)
      let T₀ := (l i).mapTriangle.obj (Triangle.mk f g h)
      refine ⟨_, _, T₀.mor₁ ≫ (adj i).counit.app b, inv ((adj i).counit.app b) ≫ T₀.mor₂,
        T₀.mor₃, isomorphic_distinguished _ ((l i).map_distinguished _ hT) _ ?_,
        fun j hj => hcomm i j k (hk j hj), (hK' _).2 (hlocal n hn)⟩
      refine Triangle.isoMk _ _ (Iso.refl _) (asIso ((adj i).counit.app b)).symm (Iso.refl _)
        ?_ ?_ ?_
      · exact (assoc _ _ _).trans ((congrArg (T₀.mor₁ ≫ ·)
          (IsIso.hom_inv_id ((adj i).counit.app b))).trans
          ((comp_id T₀.mor₁).trans (id_comp T₀.mor₁).symm))
      · exact comp_id _
      · exact (congrArg (T₀.mor₃ ≫ ·) ((shiftFunctor (B i) (1 : ℤ)).map_id _)).trans
          ((comp_id T₀.mor₃).trans (id_comp T₀.mor₃).symm)
    obtain ⟨LS, adjS, hLS⟩ := hS.exists_reflector
    let := adjS.leftAdjointCommShift ℤ
    have := adjS.commShift_of_rightAdjoint ℤ
    have := adjS.isTriangulated_leftAdjoint
    have : ∀ J : Type w, K'.rightOrthogonal.IsClosedUnderColimitsOfShape (Discrete J) :=
      fun J => ⟨fun W ⟨p⟩ => (hK' W).2 (PA.prop_of_isColimit
        (isColimitOfPreserves (r i) p.isColimit) fun j => (hK' _).1 (p.prop_diag_obj j))⟩
    have hKS : ∀ b, IsZero (LS.obj b) ↔ IsZero ((PT.ι ⋙ L).obj (RU.obj b)) := fun b =>
      (hLS b).trans (hL _).symm
    have hBC : ∀ x, IsIso (adjS.unit.app ((PT.ι ⋙ l i).obj (RY.obj x))) := fun x =>
      adjS.isIso_unit_app_of_iso
        (Iso.refl (K'.rightOrthogonal.ι.obj ⟨_, (hK' _).2 (hlocal _ x.property)⟩))
    obtain ⟨P, hP, hPgen⟩ := exists_compact_generators adjY adjU hY adjS hKS hBC Q hQ
      (fun a => (hLS _).2 (hQker a)) (fun b hb => hQgen b ((hLS b).1 hb)) G hG hGgen E hE hEgen
    exact ⟨κ ⊕ β, P, hP, hPgen⟩

variable (hcover : ∀ M, (∀ i, IsZero ((l i).obj M)) → IsZero M)

include adj hcomm hgen hker hcover in
/-- **Compact generators from a finite affine cover.** -/
theorem exists_compact_generators_of_family [Finite ι] :
    ∃ (β : Type w) (E : β → T), (∀ a, factorsFiniteSums.{w} T (E a)) ∧
      ∀ X, (∀ (a : β) (n : ℤ) (f : (E a)⟦n⟧ ⟶ X), f = 0) → IsZero X := by
  have := Fintype.ofFinite ι
  obtain ⟨β, E, hE, hEgen⟩ := exists_compact_generators_local adj hcomm hgen hker Finset.univ
  let P := (kernelOn (localisationKernel l) Finset.univ).rightOrthogonal
  have := isClosedUnderColimitsOfShape_localisationKernel.{w} adj
  have : ∀ J : Type w, P.IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => isClosedUnderColimitsOfShape_kernelOn _ (hasLocalTriangles_localisationKernel adj)
      (preservesKernel_localisationKernel adj hcomm) Finset.univ J
  have hall : ∀ M, P M := fun M X f hX =>
    (hcover X fun i => hX i (Finset.mem_univ i)).eq_of_src f 0
  refine ⟨β, fun a => (E a).obj, fun a J Y _ f => ?_, fun X hX => ?_⟩
  · have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (P.lift (𝟭 T) hall) := fun J =>
      have : PreservesColimitsOfShape (Discrete J) (P.lift (𝟭 T) hall ⋙ P.ι) :=
        preservesColimitsOfShape_of_natIso (P.liftCompιIso _ _).symm
      preservesColimitsOfShape_of_reflects_of_preserves _ P.ι
    exact factorsFiniteSums_of_fullyFaithful (F := P.lift (𝟭 T) hall) (hE a) Y f
  · exact (P.ι.map_isZero (hEgen ⟨X, hall X⟩ fun a n f =>
      ObjectProperty.hom_ext _ ((cancel_epi ((P.ι.commShiftIso n).inv.app (E a))).1
        ((hX a n _).trans comp_zero.symm))) : IsZero X)

end CategoryTheory.Triangulated
