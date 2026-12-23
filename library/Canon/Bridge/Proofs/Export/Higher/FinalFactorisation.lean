import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalFactorisation

/-!
# Functors with contractible comma categories, in any universe

For a functor between small categories all of whose categories of structured arrows have
contractible nerves, the nerve is a right anodyne map followed by a map with a right anodyne
section. The older proof is carried out in the lowest universe only; its steps are redone here
for small categories of an arbitrary universe.

See more: Lurie, *Higher topos theory*, Theorem 4.1.3.1.

## Main results

* `Export.UnderNerve.rightAnodyne_baseChange_map`: base change along the nerve of a coslice
  category keeps right anodyne maps.
* `Export.exists_finalFactorisation`: the factorisation.
* `Export.isColimitCocone_nerveMap_iff`: restriction along such a functor keeps and detects
  colimit cocones in quasicategories.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

namespace Export

namespace UnderNerve

section StructuredArrows

variable {C L : Type u} [SmallCategory C] [SmallCategory L] (s : C ⥤ L) (l : L)

/-- The object of the coslice category given by a structured arrow. -/
def toUnder : StructuredArrow l s ⥤ Under l where
  obj X := Under.mk X.hom
  map f := Under.homMk (s.map f.right) (StructuredArrow.w f)

/-- A chain of structured arrows is known by its chain in `C` and its chain under `l`. -/
theorem pair_injective {J : Type} [Category J] {F F' : J ⥤ StructuredArrow l s}
    (h₁ : F ⋙ StructuredArrow.proj l s = F' ⋙ StructuredArrow.proj l s)
    (h₂ : F ⋙ toUnder s l = F' ⋙ toUnder s l) : F = F' := by
  refine CategoryTheory.Functor.ext (fun j ↦ ?_) fun j k a ↦ ?_
  · have e₁ : (F.obj j).right = (F'.obj j).right := Functor.congr_obj h₁ j
    have e₂ : Under.mk (F.obj j).hom = Under.mk (F'.obj j).hom := Functor.congr_obj h₂ j
    revert e₁ e₂
    generalize F.obj j = X
    generalize F'.obj j = Y
    obtain ⟨⟨⟨⟩⟩, b, f⟩ := X
    obtain ⟨⟨⟨⟩⟩, c, g⟩ := Y
    rintro (rfl : b = c) e₂
    have : f = g := by
      injection e₂ with _ _ h₃
    subst this
    rfl
  · apply StructuredArrow.ext
    have := Functor.congr_hom h₁ a
    simpa using! this

/-- Chains in `C` and under `l` over the same chain of `L` come from structured arrows. -/
theorem exists_pair {J : Type} [Category J] (x : J ⥤ C) (w : J ⥤ Under l)
    (h : x ⋙ s = w ⋙ Under.forget l) :
    ∃ F : J ⥤ StructuredArrow l s, F ⋙ StructuredArrow.proj l s = x ∧ F ⋙ toUnder s l = w := by
  have key : ∀ {a b : L} (f : l ⟶ a) (e : a = b), Under.mk (f ≫ eqToHom e) = Under.mk f := by
    rintro a _ f rfl
    simp
  have hw : ∀ {j k : J} (a : j ⟶ k), (w.obj j).hom ≫ (w.map a).right = (w.obj k).hom :=
    fun a ↦ Under.w (w.map a)
  have he : ∀ j : J, s.obj (x.obj j) = (w.obj j).right := Functor.congr_obj h
  have hm : ∀ {j k : J} (a : j ⟶ k),
      s.map (x.map a) = eqToHom (he j) ≫ (w.map a).right ≫ eqToHom (he k).symm :=
    fun a ↦ Functor.congr_hom h a
  let F : J ⥤ StructuredArrow l s :=
    { obj := fun j ↦ StructuredArrow.mk ((w.obj j).hom ≫ eqToHom (he j).symm)
      map := fun {j k} a ↦ StructuredArrow.homMk (x.map a) (by
        simp only [StructuredArrow.mk_hom_eq_self, hm a]
        rw [← hw a]
        simp) }
  refine ⟨F, rfl, CategoryTheory.Functor.ext (fun j ↦ (key _ _).trans ?_) fun j k a ↦ ?_⟩
  · exact (StructuredArrow.eq_mk (w.obj j)).symm
  · apply Under.UnderMorphism.ext
    change s.map (x.map a) = _
    have hr : ∀ {X Y : Under l} (p : X = Y),
        (eqToHom p).right = eqToHom (congrArg (·.right) p) := by
      rintro X _ rfl
      rfl
    simp [hm a, toUnder, F]
    erw [hr]

variable {s l}

variable {B : SSet.{u}} (e : nerve C ≅ B) (π : B ⟶ nerve L) (he : e.hom ≫ π = nerveMap s)

include he

/-- The structured arrows, as simplices of `B` and chains under `l` with the same image. -/
theorem bijective_pair (m : SimplexCategoryᵒᵖ) :
    (∀ x : (nerve (StructuredArrow l s)).obj m,
      π.app m ((nerveMap (StructuredArrow.proj l s) ≫ e.hom).app m x) =
        (nerveMap (Under.forget l)).app m ((nerveMap (toUnder s l)).app m x)) ∧
    (Function.Injective fun x : (nerve (StructuredArrow l s)).obj m ↦
      ((nerveMap (StructuredArrow.proj l s) ≫ e.hom).app m x,
        (nerveMap (toUnder s l)).app m x)) ∧
    ∀ (b : B.obj m) (w : (nerve (Under l)).obj m),
      π.app m b = (nerveMap (Under.forget l)).app m w →
      ∃ x : (nerve (StructuredArrow l s)).obj m,
        (nerveMap (StructuredArrow.proj l s) ≫ e.hom).app m x = b ∧
          (nerveMap (toUnder s l)).app m x = w := by
  refine ⟨fun x ↦ ConcreteCategory.congr_hom (NatTrans.congr_app he m) _, fun x y hxy ↦ ?_,
    fun b w hbw ↦ ?_⟩
  · exact pair_injective s l (((isIso_iff_bijective (e.hom.app m)).1 inferInstance).1
      (congrArg Prod.fst hxy)) (congrArg Prod.snd hxy)
  · obtain ⟨c, rfl⟩ := ((isIso_iff_bijective (e.hom.app m)).1 inferInstance).2 b
    obtain ⟨F, hF, hF'⟩ := exists_pair s l c w
      ((ConcreteCategory.congr_hom (NatTrans.congr_app he m) c).symm.trans hbw)
    exact ⟨F, congrArg (e.hom.app m) hF, hF'⟩

/-- The map from structured arrows to the base change. -/
noncomputable def toComplex : nerve (StructuredArrow l s) ⟶
    (baseChange.complex (nerveMap (Under.forget l)) π : SSet.{u}) :=
  Subcomplex.lift (lift (nerveMap (StructuredArrow.proj l s) ≫ e.hom) (nerveMap (toUnder s l)))
    (by rintro m - ⟨x, rfl⟩; exact (bijective_pair e π he m).1 x)

/-- The base change is the nerve of the structured arrows. -/
theorem isIso_toComplex : IsIso (toComplex (l := l) e π he) := by
  have : ∀ m, IsIso ((toComplex (l := l) e π he).app m) := fun m ↦ by
    obtain ⟨-, hinj, hsurj⟩ := bijective_pair (l := l) e π he m
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ hinj (congrArg Subtype.val hxy), ?_⟩
    rintro ⟨⟨b, w⟩, hbw⟩
    obtain ⟨x, hx, hx'⟩ := hsurj b w hbw
    exact ⟨x, Subtype.ext (Prod.ext hx hx')⟩
  exact NatIso.isIso_of_isIso_app _

/-- If `B` is the nerve of `C`, base change along `nerve (Under l) ⟶ nerve L` carries a subcomplex
`A` of `B` to a right anodyne map as soon as the structured arrows over `A` are right anodyne among
all of them. -/
theorem rightAnodyne_map_of_preimage (A : B.Subcomplex)
    (h : rightAnodyne (A.preimage (nerveMap (StructuredArrow.proj l s) ≫ e.hom)).ι) :
    rightAnodyne (baseChange.map (nerveMap (Under.forget l)) (π := A.ι ≫ π) A.ι rfl) := by
  let p : nerve (StructuredArrow l s) ⟶ B := nerveMap (StructuredArrow.proj l s) ≫ e.hom
  let v := nerveMap (toUnder s l)
  let f : (A.preimage p : SSet.{u}) ⟶
      (baseChange.complex (nerveMap (Under.forget l)) (A.ι ≫ π) : SSet.{u}) :=
    { app := fun m ↦ ↾fun x ↦
        ⟨(⟨p.app m x.1, x.2⟩, v.app m x.1), (bijective_pair e π he m).1 x.1⟩
      naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        Subtype.ext (Prod.ext (Subtype.ext (NatTrans.naturality_apply p a x.1))
          (NatTrans.naturality_apply v a x.1)) }
  have hf : IsIso f := by
    have : ∀ m, IsIso (f.app m) := fun m ↦ by
      obtain ⟨-, hinj, hsurj⟩ := bijective_pair (l := l) e π he m
      rw [isIso_iff_bijective]
      refine ⟨fun x y hxy ↦ Subtype.ext (hinj ?_), ?_⟩
      · exact Prod.ext (congrArg (fun z ↦ z.1.1.1) hxy) (congrArg (fun z ↦ z.1.2) hxy)
      · rintro ⟨⟨b, w⟩, hbw⟩
        obtain ⟨x, hx, hx'⟩ := hsurj b.1 w hbw
        exact ⟨⟨x, show p.app m x ∈ A.obj m from hx ▸ b.2⟩,
          Subtype.ext (Prod.ext (Subtype.ext hx) hx')⟩
    exact NatIso.isIso_of_isIso_app f
  have := isIso_toComplex (l := l) e π he
  refine (rightAnodyne.arrow_mk_iso_iff ?_).1 h
  exact Arrow.isoMk (asIso f) (asIso (toComplex e π he)) rfl

omit he

/-- The monotone map moving the predecessor of `i` to `i`. -/
def push {N : ℕ} (i a : Fin (N + 1)) : Fin (N + 1) :=
  if a.1 + 1 = i.1 then i else a

/-- Pushing moves points upwards. -/
theorem le_push {N : ℕ} (i a : Fin (N + 1)) : a ≤ push i a := by
  unfold push
  split <;> omega

/-- Pushing is monotone. -/
theorem monotone_push {N : ℕ} (i : Fin (N + 1)) : Monotone (push i) := by
  intro a b hab
  unfold push
  split <;> split <;> omega

variable {N : ℕ} (i : Fin (N + 1)) (t : ULift.{u} (Fin (N + 1)) ⥤ L)

/-- Moving structured arrows away from the predecessor of `i`. -/
def pushFunctor : StructuredArrow l t ⥤ StructuredArrow l t where
  obj X := StructuredArrow.mk (X.hom ≫ t.map (homOfLE (le_push i X.right.down) :
    X.right ⟶ ULift.up (push i X.right.down)))
  map {X Y} f := StructuredArrow.homMk (homOfLE (show
    (ULift.up (push i X.right.down) : ULift.{u} (Fin (N + 1))) ≤ ULift.up (push i Y.right.down) from
      monotone_push i (leOfHom (X := ULift.{u} (Fin (N + 1))) f.right))) (by
    simp only [StructuredArrow.mk_hom_eq_self, StructuredArrow.mk_right, Category.assoc,
      ← Functor.map_comp]
    rw [← StructuredArrow.w f, Category.assoc, ← Functor.map_comp]
    rfl)

/-- Structured arrows move towards their push. -/
def pushTrans : 𝟭 (StructuredArrow l t) ⟶ pushFunctor i t where
  app X := StructuredArrow.homMk (homOfLE (le_push i X.right.down)) rfl

/-- The structured arrows over a horn of positive index are right anodyne among all of them. -/
theorem rightAnodyne_horn_preimage {n : ℕ} (i : Fin (n + 2)) (hi : 0 < i)
    (t : ULift.{u} (Fin (n + 2)) ⥤ L) :
    rightAnodyne ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage
      (nerveMap (StructuredArrow.proj l t) ≫ (stdSimplex.isoNerve (n + 1)).inv)).ι := by
  let H := NerveFunctor.cylinderMap (pushTrans (l := l) i t)
  have mem : ∀ (m : SimplexCategoryᵒᵖ) (F : (nerve (StructuredArrow l t)).obj m),
      F ∈ ((Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage
        (nerveMap (StructuredArrow.proj l t) ≫ (stdSimplex.isoNerve (n + 1)).inv)).obj m ↔
      ∃ j ≠ i, ∀ k, (F.obj k).right.down ≠ j := by
    intro m F
    change Set.range (fun k ↦ (F.obj k).right.down) ∪ {i} ≠ Set.univ ↔ _
    simp [Set.ne_univ_iff_exists_notMem]
  have vert : ∀ (m : SimplexCategoryᵒᵖ) (F : (nerve (StructuredArrow l t)).obj m)
      (e : (Δ[1] : SSet.{u}).obj m) (k : Fin (m.unop.len + 1)),
      ((H.app m (F, e)).obj k).right.down =
        if stdSimplex.asOrderHom e k = 0 then (F.obj k).right.down
        else push i (F.obj k).right.down := by
    intro m F e k
    change (((ComposableArrows.mk₁ (pushTrans i t)).obj (stdSimplex.asOrderHom e k)).obj
      (F.obj k)).right.down = _
    generalize stdSimplex.asOrderHom e k = c
    fin_cases c <;> rfl
  refine rightAnodyne_of_deformation _ H (NerveFunctor.nerveHomotopy (pushTrans i t)).h₀ ?_
  rintro m ⟨F, e⟩ hz
  refine (mem m (H.app m (F, e))).2 ?_
  rcases hz with ⟨-, he⟩ | ⟨hF, -⟩
  · refine ⟨⟨i.1 - 1, by omega⟩, by simp [Fin.ext_iff]; omega, fun k ↦ ?_⟩
    have hk : stdSimplex.asOrderHom e k ≠ 0 := fun hk ↦ he (Set.eq_univ_iff_forall.2 fun c ↦ by
      fin_cases c
      · exact Or.inl ⟨k, hk⟩
      · exact Or.inr rfl)
    rw [vert, if_neg hk, push]
    split <;> simp [Fin.ext_iff] <;> omega
  · obtain ⟨j, hji, hj⟩ := (mem m F).1 hF
    refine ⟨j, hji, fun k ↦ ?_⟩
    rw [vert, push]
    split_ifs
    · exact hj k
    · exact hji.symm
    · exact hj k

/-- Base change along `nerve (Under l) ⟶ nerve L` preserves right anodyne maps. -/
theorem rightAnodyne_baseChange_map {B B' : SSet.{u}} {i : B ⟶ B'} (hi : rightAnodyne i)
    {π : B ⟶ nerve L} {π' : B' ⟶ nerve L} (h : i ≫ π' = π) :
    rightAnodyne (baseChange.map (nerveMap (Under.forget l)) i h) := by
  refine SSet.rightAnodyne_baseChange_map (fun n j hj σ ↦ ?_) hi h
  let t := (nerveFunctor.fullyfaithful.preimage (X := Cat.of (ULift.{u} (Fin (n + 2))))
    (Y := Cat.of L) ((stdSimplex.isoNerve (n + 1)).inv ≫ σ)).toFunctor
  have ht : (stdSimplex.isoNerve (n + 1)).inv ≫ σ = nerveMap t :=
    (nerveFunctor.fullyfaithful.map_preimage (X := Cat.of (ULift.{u} (Fin (n + 2))))
      (Y := Cat.of L) _).symm
  exact rightAnodyne_map_of_preimage (stdSimplex.isoNerve (n + 1)).symm σ ht _
    (rightAnodyne_horn_preimage j hj t)

end StructuredArrows

section Coslice

variable {L : Type u} [SmallCategory L] (l : L)

/-- The chain under `l` constant at the identity of `l`. -/
def constUnder : nerve (Under l) ⟶ nerve (Under l) :=
  nerveMap ((Functor.const (Under l)).obj (Under.mk (𝟙 l)))

/-- The identity of `l` maps to every object under `l`. -/
def fromId : (Functor.const (Under l)).obj (Under.mk (𝟙 l)) ⟶ 𝟭 (Under l) where
  app X := Under.homMk X.hom (Category.id_comp _)
  naturality _ _ _ := Under.mkIdInitial.hom_ext _ _

/-- The contraction of the nerve of the coslice category to the identity of `l` keeps that
point. -/
theorem cylinderMap_fromId_constUnder {m : SimplexCategoryᵒᵖ} (w : (nerve (Under l)).obj m)
    (e : (Δ[1] : SSet.{u}).obj m) :
    (NerveFunctor.cylinderMap (fromId l)).app m ((constUnder l).app m w, e) =
      (constUnder l).app m w := by
  have hobj : ∀ k, ((NerveFunctor.cylinderMap (fromId l)).app m
      ((constUnder l).app m w, e)).obj k = Under.mk (𝟙 l) := fun k ↦ by
    change ((ComposableArrows.mk₁ (fromId l)).obj (stdSimplex.asOrderHom e k)).obj
      (Under.mk (𝟙 l)) = _
    generalize stdSimplex.asOrderHom e k = c
    fin_cases c <;> rfl
  refine CategoryTheory.Functor.ext hobj fun a b f ↦ ?_
  exact (Under.mkIdInitial.ofIso (eqToIso (hobj a).symm)).hom_ext _ _

/-- The cylinder of a natural transformation at time `0`. -/
theorem cylinderMap_ι₀ {C D : Type u} [SmallCategory C] [SmallCategory D] {F G : C ⥤ D} (τ : F ⟶ G)
    {m : SimplexCategoryᵒᵖ} (w : (nerve C).obj m) :
    (NerveFunctor.cylinderMap τ).app m ((ι₀ : nerve C ⟶ nerve C ⊗ Δ[1]).app m w) =
      (nerveMap F).app m w := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NerveFunctor.nerveHomotopy τ).h₀ m) w
  rw [NatTrans.comp_app_apply] at h
  exact h

/-- The cylinder of a natural transformation at time `1`. -/
theorem cylinderMap_ι₁ {C D : Type u} [SmallCategory C] [SmallCategory D] {F G : C ⥤ D} (τ : F ⟶ G)
    {m : SimplexCategoryᵒᵖ} (w : (nerve C).obj m) :
    (NerveFunctor.cylinderMap τ).app m ((ι₁ : nerve C ⟶ nerve C ⊗ Δ[1]).app m w) =
      (nerveMap G).app m w := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (NerveFunctor.nerveHomotopy τ).h₁ m) w
  rw [NatTrans.comp_app_apply] at h
  exact h

/-- The contraction starts at the identity of `l`. -/
theorem cylinderMap_fromId_ι₀ {m : SimplexCategoryᵒᵖ} (w : (nerve (Under l)).obj m) :
    (NerveFunctor.cylinderMap (fromId l)).app m
      ((ι₀ : nerve (Under l) ⟶ nerve (Under l) ⊗ Δ[1]).app m w) = (constUnder l).app m w :=
  cylinderMap_ι₀ (fromId l) w

/-- The contraction ends at the identity map. -/
theorem cylinderMap_fromId_ι₁ {m : SimplexCategoryᵒᵖ} (w : (nerve (Under l)).obj m) :
    (NerveFunctor.cylinderMap (fromId l)).app m
      ((ι₁ : nerve (Under l) ⟶ nerve (Under l) ⊗ Δ[1]).app m w) = w :=
  cylinderMap_ι₁ (fromId l) w

/-- The identity of `l`, as a vertex of the nerve of the coslice category. -/
noncomputable def idVertex : (Δ[0] : SSet.{u}) ⟶ nerve (Under l) :=
  yonedaEquiv.symm (nerveEquiv.symm (Under.mk (𝟙 l)))

/-- The constant chain at the identity is the degenerate one on that vertex. -/
theorem constUnder_app_eq_idVertex {m : SimplexCategoryᵒᵖ} (w : (nerve (Under l)).obj m)
    (y : (Δ[0] : SSet.{u}).obj m) : (constUnder l).app m w = (idVertex l).app m y :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ Under.mkIdInitial.hom_ext _ _

/-- A vertex at `l` lies under the vertex of the identity of `l`. -/
theorem idVertex_forget (σ : (Δ[0] : SSet.{u}) ⟶ nerve L) (hl : nerveEquiv (yonedaEquiv σ) = l) :
    idVertex l ≫ nerveMap (Under.forget l) = σ := by
  refine yonedaEquiv.injective (nerveEquiv.injective (Eq.trans ?_ hl.symm))
  rfl

/-- The fibre of a right fibration over a vertex `l` is weakly equivalent to its base change along
`nerve (Under l) ⟶ nerve L`. -/
theorem isWeakEquivalence_fibreInclusion {Z : SSet.{u}} {p : Z ⟶ nerve L}
    (hp : IsRightFibration_o p) (σ : (Δ[0] : SSet.{u}) ⟶ nerve L)
    (hl : nerveEquiv (yonedaEquiv σ) = l) :
    Canon.IsWeakEquivalence (baseChange.fibreInclusion (nerveMap (Under.forget l))
      (idVertex_forget l σ hl) p) :=
  baseChange.isWeakEquivalence_fibreInclusion (nerveMap (Under.forget l)) (idVertex_forget l σ hl)
    (c := NerveFunctor.cylinderMap (fromId l))
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦
      (cylinderMap_fromId_ι₀ l w).trans (constUnder_app_eq_idVertex l w _))
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun w ↦ cylinderMap_fromId_ι₁ l w)
    (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨y, e⟩ ↦ by
      change (NerveFunctor.cylinderMap (fromId l)).app m ((idVertex l).app m y, e) =
        (idVertex l).app m y
      rw [← constUnder_app_eq_idVertex l ((idVertex l).app m y) y]
      exact cylinderMap_fromId_constUnder l _ e) hp

/-- The fibre of a right fibration over a vertex `l` is contractible if its base change along
`nerve (Under l) ⟶ nerve L` is. -/
theorem isWeakEquivalence_vertexFibre {Z : SSet.{u}} {p : Z ⟶ nerve L} (hp : IsRightFibration_o p)
    (σ : (Δ[0] : SSet.{u}) ⟶ nerve L) (hl : nerveEquiv (yonedaEquiv σ) = l)
    (hE : Canon.IsWeakEquivalence (terminal.from
      (baseChange.complex (nerveMap (Under.forget l)) p : SSet.{u}))) :
    Canon.IsWeakEquivalence (terminal.from (vertexFibre p σ : SSet.{u})) := by
  have := (isWeakEquivalence_fibreInclusion l hp σ hl).comp hE
  rwa [terminal.comp_from] at this

end Coslice

end UnderNerve

open UnderNerve in
/-- The nerve of a functor with contractible categories of structured arrows is a right anodyne
map followed by a map with a right anodyne section. -/
theorem exists_finalFactorisation {K L : Type u} [SmallCategory K] [SmallCategory L] (Φ : K ⥤ L)
    (hΦ : ∀ l : L, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ)))) :
    ∃ (Z : SSet.{u}) (i : nerve K ⟶ Z) (p : Z ⟶ nerve L) (s : nerve L ⟶ Z),
      rightAnodyne i ∧ rightAnodyne s ∧ i ≫ p = nerveMap Φ ∧ s ≫ p = 𝟙 _ := by
  obtain ⟨Z, i, p, -, hi, hp, hip⟩ := exists_rightAnodyne_comp_isRightFibration (nerveMap Φ)
  obtain ⟨s, -, hs, hsp⟩ := exists_rightAnodyne_section
    (hp.rlp_of_isWeakEquivalence_vertexFibre fun σ ↦ by
      refine isWeakEquivalence_vertexFibre _ hp σ rfl ?_
      let l := nerveEquiv (yonedaEquiv σ)
      have := isIso_toComplex (l := l) (Iso.refl _) (nerveMap Φ) (Category.id_comp _)
      have hK : Canon.IsWeakEquivalence (terminal.from
          (baseChange.complex (nerveMap (Under.forget l)) (nerveMap Φ) : SSet.{u})) :=
        (Canon.IsWeakEquivalence.of_isIso (toComplex (l := l) (Iso.refl _) (nerveMap Φ)
          (Category.id_comp _))).comp_iff_right.1 (by rw [terminal.comp_from]; exact hΦ l)
      refine (Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_anodyne
        (anodyneExtensions_of_rightAnodyne
          (UnderNerve.rightAnodyne_baseChange_map (l := l) hi hip)))).1 ?_
      rw [terminal.comp_from]
      exact hK)
  exact ⟨Z, i, p, s, hi, hs, hip, hsp⟩

/-- Restriction along the nerve of a functor with contractible categories of structured arrows
keeps and detects colimit cocones. -/
theorem isColimitCocone_nerveMap_iff {K L : Type u} [SmallCategory K] [SmallCategory L] (Φ : K ⥤ L)
    (hΦ : ∀ l : L, Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow l Φ))))
    {X : SSet.{u}} [Quasicategory X] {k : nerve L ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌}
    (hk : ι₁ ≫ k = const z) :
    InfinityCat.IsColimitCocone (nerveMap Φ ▷ Δ[1] ≫ k) z ↔ InfinityCat.IsColimitCocone k z := by
  obtain ⟨Z, i, p, s, hi, hs, hip, hsp⟩ := exists_finalFactorisation Φ hΦ
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  have : Mono s := rightAnodyne_le_monomorphisms _ hs
  have hk' : ι₁ ≫ p ▷ Δ[1] ≫ k = const z := by rw [ι₁_comp_assoc, hk, comp_const]
  have h₁ := IsColimitCylinder.precomp_iff_rightAnodyne hk' i hi
  have h₂ := IsColimitCylinder.precomp_iff_rightAnodyne hk' s hs
  rw [← comp_whiskerRight_assoc, hip] at h₁
  rw [← comp_whiskerRight_assoc, hsp, id_whiskerRight, Category.id_comp] at h₂
  rw [InfinityCat.isColimitCocone_iff_isColimitCylinder,
    InfinityCat.isColimitCocone_iff_isColimitCylinder]
  exact h₁.trans h₂.symm

end Export
