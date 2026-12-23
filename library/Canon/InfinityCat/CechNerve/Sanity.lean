import Canon.InfinityCat.CechNerve
import Canon.InfinityCat.PowerFunctor.Sanity
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.OverSliceNerve
import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Tests for Čech nerves in an ∞-category

* In the nerve of a category with fibre products a simplicial object is a Čech nerve of `f`
  exactly when it is isomorphic to the Čech nerve of `f` in the sense of `Arrow.cechNerve`
  (`isCechNerve_nerveMap_iff`); so every morphism has one and any two are isomorphic.
* The Čech nerve of an identity is constant (`isCechNerve_id_const`).
* For a map of sets that is not injective the constant simplicial object at the source is no
  Čech nerve (`not_isCechNerve_const`).
* In any simplicial set, the object in degree zero of a Čech nerve of `f : c → d` is equivalent
  to `c` (`isCechNerve_degree_zero`).
-/

namespace InfinityCat

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

universe u

open FintypeCat HigherCat

/-- An isomorphism of simplicial sets carries power functors to power functors. -/
theorem isPowerFunctor_comp_iso {C C' : SSet.{u}} (e : C ⟶ C') [IsIso e] {c : C _⦋0⦌}
    {F : nerve Skeleton.{u}ᵒᵖ ⟶ C} (hF : IsPowerFunctor c F) :
    IsPowerFunctor (e.app _ c) (F ≫ e) := by
  obtain ⟨⟨f, hf⟩, h⟩ := hF
  refine ⟨⟨f.map e, hf.map e⟩, fun n ↦ ?_⟩
  have hp : pointsCocone (F ≫ e) n = pointsCocone F n ≫ opFunctor.map e := by
    simp only [pointsCocone, Functor.map_comp, Category.assoc]
  rw [hp]
  exact (isColimitCocone_comp_iso_iff (opFunctor.map e) _ _).2 (h n)

variable {D : Type u} [SmallCategory D]

/-- In the nerve of a category, a Čech nerve of `f` is a simplicial object isomorphic to the
one underlying a power of `f` in the category of objects over the target. -/
theorem isCechNerve_iff_exists_power {c d : D} (f : c ⟶ d)
    (X : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ D) :
    IsCechNerve (D := nerve D) (nerve.edgeMk f) (nerveMap X) ↔
      ∃ G : Skeleton.{u}ᵒᵖ ⥤ Over d, IsPowerFunctor (nerveEquiv.symm (Over.mk f)) (nerveMap G) ∧
        Nonempty (AsSmall.down ⋙ simplexToFin.op ⋙ G ⋙ Over.forget d ≅ X) := by
  have := isIso_overToSlice d
  constructor
  · rintro ⟨F, hF, hX⟩
    have h := isPowerFunctor_comp_iso (inv (overToSlice d)) hF
    have hv : (inv (overToSlice d)).app (op ⦋0⦌)
        (altSliceOver.coneVertex _ (nerve.edgeMk f).edge (nerve.edgeMk f).tgt_eq) =
        nerveEquiv.symm (Over.mk f) := by
      rw [← overToSlice_app_mk d f]
      exact congrArg (fun φ : nerve (Over d) ⟶ nerve (Over d) ↦ φ.app _ _)
        (IsIso.hom_inv_id (overToSlice d))
    rw [hv, ← nerveMap_functorOfNerveMap (F ≫ inv (overToSlice d))] at h
    have hF' : F = nerveMap (functorOfNerveMap (F ≫ inv (overToSlice d))) ≫ overToSlice d := by
      rw [nerveMap_functorOfNerveMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [hF', simplicialPower, Category.assoc, Category.assoc, overToSlice_comp_forget] at hX
    exact ⟨_, h, nonempty_iso_of_areNaturallyEquivalent_nerveMap hX⟩
  · rintro ⟨G, hG, ⟨j⟩⟩
    have hF' := isPowerFunctor_comp_iso (overToSlice d) hG
    rw [overToSlice_app_mk] at hF'
    refine ⟨_, hF', nerveHomotopy j.hom, ?_, ι₁_nerveHomotopy _,
      (isInvertibleTransformation_nerveHomotopy_iff _).2 fun _ ↦ inferInstance⟩
    rw [ι₀_nerveHomotopy, simplicialPower, Category.assoc, Category.assoc,
      overToSlice_comp_forget]
    rfl

section Comparison

variable [HasFiniteWidePullbacks D] {c d : D} (f : c ⟶ d)

/-- The simplicial object underlying a power of `f` in the category of objects over `d` is the
Čech nerve of `f`. -/
theorem nonempty_iso_cechNerve {G : Skeleton.{u}ᵒᵖ ⥤ Over d}
    (hG : IsPowerFunctor (nerveEquiv.symm (Over.mk f)) (nerveMap G)) :
    Nonempty (simplexToFin.{u}.op ⋙ G ⋙ Over.forget d ≅ (Arrow.mk f).cechNerve) := by
  obtain ⟨⟨h₁⟩, h⟩ := (isPowerFunctor_nerveMap_iff _ G).1 hG
  let p (n : ℕ) (i : ULift.{u} (Fin n)) : G.obj (op (Skeleton.mk n)) ⟶ Over.mk f :=
    G.map (point n i).op ≫ h₁.hom
  let L (n : ℕ) : Over d :=
    Over.mk (WidePullback.base fun _ : Fin (n + 1) ↦ f)
  let v (n : ℕ) : G.obj (op (Skeleton.mk (n + 1))) ⟶ L n :=
    Over.homMk (WidePullback.lift (G.obj (op (Skeleton.mk (n + 1)))).hom
      (fun i ↦ (p (n + 1) ⟨i⟩).left) fun i ↦ Over.w (p (n + 1) ⟨i⟩)) (WidePullback.lift_base _ _ _ _)
  let w (n : ℕ) : L n ⟶ G.obj (op (Skeleton.mk (n + 1))) :=
    Fan.IsLimit.lift (h (n + 1)).some fun i ↦
      (Over.homMk (WidePullback.π _ i.down) (WidePullback.π_arrow _ _) : L n ⟶ Over.mk f) ≫
        h₁.inv
  have hv (n : ℕ) (i : Fin (n + 1)) :
      (v n).left ≫ WidePullback.π _ i = (p (n + 1) ⟨i⟩).left :=
    WidePullback.lift_π _ _ _ _ _
  have hw (n : ℕ) (i : ULift.{u} (Fin (n + 1))) :
      w n ≫ p (n + 1) i = Over.homMk (WidePullback.π _ i.down) (WidePullback.π_arrow _ _) := by
    rw [← Category.assoc]
    refine (congrArg (· ≫ h₁.hom) (Fan.IsLimit.fac (h (n + 1)).some _ i)).trans ?_
    rw [Category.assoc, h₁.inv_hom_id, Category.comp_id]
  refine ⟨NatIso.ofComponents (fun a ↦
    ⟨(v a.unop.len).left, (w a.unop.len).left, ?_, ?_⟩) fun {a b} g ↦ ?_⟩
  · refine congrArg CommaMorphism.left (?_ : v a.unop.len ≫ w a.unop.len = 𝟙 _)
    refine Fan.IsLimit.hom_ext (h _).some _ _ fun i ↦ (cancel_mono h₁.hom).1 ?_
    refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (v _ ≫ ·) (hw _ i)).trans ?_
    rw [Category.id_comp]
    exact Over.OverMorphism.ext (hv _ _)
  · refine WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_
    · exact (Category.assoc _ _ _).trans ((congrArg ((w _).left ≫ ·) (hv _ i)).trans
        ((congrArg CommaMorphism.left (hw _ ⟨i⟩)).trans (Category.id_comp _).symm))
    · exact ((Category.assoc _ _ _).trans ((congrArg ((w _).left ≫ ·) (Over.w (v _))).trans
        (Over.w (w _)))).trans (Category.id_comp _).symm
  · refine WidePullback.hom_ext _ _ _ (fun i ↦ ?_) ?_
    · have e : G.map (simplexToFin.map g.unop).op ≫ p (b.unop.len + 1) ⟨i⟩ =
          p (a.unop.len + 1) ⟨g.unop.toOrderHom i⟩ :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ h₁.hom) (G.map_comp _ _).symm)
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hv _ i))).trans
        ((congrArg CommaMorphism.left e).trans ?_)
      refine ((hv _ _).symm.trans ?_).trans (Category.assoc _ _ _).symm
      refine congrArg ((v _).left ≫ ·) ?_
      simp only [Arrow.cechNerve]
      symm
      exact WidePullback.lift_π (fun _ : Fin (b.unop.len + 1) ↦ f) (WidePullback.base fun _ : Fin (a.unop.len + 1) ↦ f)
        (fun k ↦ WidePullback.π (fun _ : Fin (a.unop.len + 1) ↦ f) (g.unop.toOrderHom k))
        (fun k ↦ WidePullback.π_arrow (fun _ : Fin (a.unop.len + 1) ↦ f) _) i
    · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w (v _)))).trans
        ((Over.w _).trans ((Over.w (v a.unop.len)).symm.trans ?_))
      exact (congrArg ((v _).left ≫ ·) (WidePullback.lift_base _ _ _ _).symm).trans
        (Category.assoc _ _ _).symm

/-- In the nerve of a category with fibre products, the Čech nerves of a morphism are the
simplicial objects isomorphic to its Čech nerve in ordinary category theory. -/
theorem isCechNerve_nerveMap_iff (X : SimplicialObject D) :
    IsCechNerve (D := nerve D) (nerve.edgeMk f) (nerveMap (AsSmall.down ⋙ X)) ↔
      Nonempty (X ≅ (Arrow.mk f).cechNerve) := by
  rw [isCechNerve_iff_exists_power]
  constructor
  · rintro ⟨G, hG, ⟨j⟩⟩
    obtain ⟨i⟩ := nonempty_iso_cechNerve f hG
    exact ⟨(Functor.isoWhiskerLeft AsSmall.up j).symm ≪≫ i⟩
  · rintro ⟨i⟩
    obtain ⟨F, hF⟩ := exists_isPowerFunctor (Over.mk f)
    rw [← nerveMap_functorOfNerveMap F] at hF
    obtain ⟨j⟩ := nonempty_iso_cechNerve f hF
    exact ⟨_, hF, ⟨Functor.isoWhiskerLeft AsSmall.down (j ≪≫ i.symm)⟩⟩

/-- In the nerve of a category with fibre products every morphism has its Čech nerve as a Čech
nerve. -/
theorem isCechNerve_cechNerve :
    IsCechNerve (D := nerve D) (nerve.edgeMk f)
      (nerveMap (AsSmall.down ⋙ (Arrow.mk f).cechNerve)) :=
  (isCechNerve_nerveMap_iff f _).2 ⟨Iso.refl _⟩

/-- Two Čech nerves of a morphism in the nerve of a category are isomorphic. -/
theorem isCechNerve_unique {X Y : SimplicialObject D}
    (hX : IsCechNerve (D := nerve D) (nerve.edgeMk f) (nerveMap (AsSmall.down ⋙ X)))
    (hY : IsCechNerve (D := nerve D) (nerve.edgeMk f) (nerveMap (AsSmall.down ⋙ Y))) :
    Nonempty (X ≅ Y) :=
  ⟨((isCechNerve_nerveMap_iff f X).1 hX).some ≪≫ ((isCechNerve_nerveMap_iff f Y).1 hY).some.symm⟩

end Comparison

/-- The Čech nerve of the identity of `c` is constant at `c`. -/
theorem isCechNerve_id_const (c : D) :
    IsCechNerve (D := nerve D) (nerve.edgeMk (𝟙 c))
      (nerveMap ((Functor.const (AsSmall.{u} SimplexCategoryᵒᵖ)).obj c)) := by
  refine (isCechNerve_iff_exists_power _ _).2 ⟨(Functor.const _).obj (Over.mk (𝟙 c)),
    (isPowerFunctor_nerveMap_iff _ _).2 ⟨⟨Iso.refl _⟩, fun n ↦ ⟨?_⟩⟩, ⟨Iso.refl _⟩⟩
  exact Fan.IsLimit.mk _ (fun s ↦ Over.mkIdTerminal.from s.pt)
    (fun s i ↦ Over.mkIdTerminal.hom_ext _ _) fun s m _ ↦ Over.mkIdTerminal.hom_ext _ _

/-- If the constant simplicial object at `c` is a Čech nerve of `f : c ⟶ d` in the nerve of a
category, then `f` is a monomorphism: the two projections of the fibre product agree. -/
theorem mono_of_isCechNerve_const {c d : D} (f : c ⟶ d)
    (h : IsCechNerve (D := nerve D) (nerve.edgeMk f)
      (nerveMap ((Functor.const (AsSmall.{u} SimplexCategoryᵒᵖ)).obj c))) : Mono f := by
  obtain ⟨G, hG, ⟨j⟩⟩ := (isCechNerve_iff_exists_power _ _).1 h
  obtain ⟨⟨h₁⟩, hl⟩ := (isPowerFunctor_nerveMap_iff _ G).1 hG
  have hn (i : Fin 2) : (G.map (simplexToFin.map (SimplexCategory.δ i)).op).left ≫
      j.hom.app (AsSmall.up.obj (op ⦋0⦌)) = j.hom.app (AsSmall.up.obj (op ⦋1⦌)) :=
    (j.hom.naturality (AsSmall.up.map (SimplexCategory.δ i).op)).trans (Category.comp_id _)
  have hp : (G.map (point 2 ⟨0⟩).op).left = (G.map (point 2 ⟨1⟩).op).left := by
    have e₀ : simplexToFin.map (SimplexCategory.δ (1 : Fin 2)) = point 2 ⟨0⟩ := by
      funext k
      obtain rfl : k = ⟨(0 : Fin 1)⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
      rfl
    have e₁ : simplexToFin.map (SimplexCategory.δ (0 : Fin 2)) = point 2 ⟨1⟩ := by
      funext k
      obtain rfl : k = ⟨(0 : Fin 1)⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
      rfl
    have := (cancel_mono (j.hom.app (AsSmall.up.obj (op ⦋0⦌)))).1 ((hn 1).trans (hn 0).symm)
    exact (congrArg (fun k ↦ (G.map k.op).left) e₀).symm.trans
      (this.trans (congrArg (fun k ↦ (G.map k.op).left) e₁))
  refine ⟨fun {z} a b hab ↦ ?_⟩
  let a' : Over.mk (a ≫ f) ⟶ Over.mk f :=
    Over.homMk (U := Over.mk (a ≫ f)) (V := Over.mk f) a rfl
  let b' : Over.mk (a ≫ f) ⟶ Over.mk f :=
    Over.homMk (U := Over.mk (a ≫ f)) (V := Over.mk f) b hab.symm
  let β : ULift.{u} (Fin 2) → (Over.mk (a ≫ f) ⟶ G.obj (op (Skeleton.mk 1))) :=
    fun i ↦ (if i.down = 0 then a' else b') ≫ h₁.inv
  let t : Over.mk (a ≫ f) ⟶ G.obj (op (Skeleton.mk 2)) := Fan.IsLimit.lift (hl 2).some β
  have ha : t ≫ G.map (point 2 ⟨0⟩).op = a' ≫ h₁.inv := Fan.IsLimit.fac (hl 2).some β ⟨0⟩
  have hb : t ≫ G.map (point 2 ⟨1⟩).op = b' ≫ h₁.inv := Fan.IsLimit.fac (hl 2).some β ⟨1⟩
  have h' : (a' ≫ h₁.inv).left = (b' ≫ h₁.inv).left :=
    (congrArg CommaMorphism.left ha).symm.trans
      ((congrArg (t.left ≫ ·) hp).trans (congrArg CommaMorphism.left hb))
  exact (cancel_mono h₁.inv.left).1 h'

/-- For the map from two points to one in finite sets, the constant simplicial object at two
points is no Čech nerve. -/
theorem not_isCechNerve_const :
    ¬ IsCechNerve (D := nerve Skeleton.{0})
      (nerve.edgeMk (show Skeleton.mk 2 ⟶ Skeleton.mk 1 from fun _ ↦ ⟨(0 : Fin 1)⟩))
      (nerveMap ((Functor.const (AsSmall.{0} SimplexCategoryᵒᵖ)).obj (Skeleton.mk 2))) := by
  intro h
  have := mono_of_isCechNerve_const _ h
  have e := (cancel_mono (show Skeleton.mk.{0} 2 ⟶ Skeleton.mk 1 from fun _ ↦ ⟨(0 : Fin 1)⟩)
    (g := (fun _ ↦ ⟨(0 : Fin 2)⟩ : Skeleton.mk.{0} 1 ⟶ Skeleton.mk 2))
    (h := (fun _ ↦ ⟨(1 : Fin 2)⟩ : Skeleton.mk.{0} 1 ⟶ Skeleton.mk 2))).1 rfl
  exact absurd (congrArg ULift.down (congrFun e ⟨(0 : Fin 1)⟩)) (by decide)

/-- The object in degree zero of a Čech nerve of `f : c → d` is equivalent to `c`: both receive
an invertible edge from one object. -/
theorem isCechNerve_degree_zero {C : SSet.{u}} {c d : C _⦋0⦌} {f : Edge c d}
    {X : nerve (AsSmall.{u} SimplexCategoryᵒᵖ) ⟶ C} (hX : IsCechNerve f X) :
    ∃ (z : C _⦋0⦌) (e : Edge z c)
      (e' : Edge z (X.app _ (nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌))))),
      IsInvertibleEdge e ∧ IsInvertibleEdge e' := by
  obtain ⟨F, ⟨⟨g, hg⟩, -⟩, H, h₀, h₁, hH⟩ := hX
  let x : (nerve (AsSmall.{u} SimplexCategoryᵒᵖ)) _⦋0⦌ :=
    nerveEquiv.symm (AsSmall.up.obj (op ⦋0⦌))
  let φ := altSliceOver.forget (SSet.yonedaEquiv.symm d)
  refine ⟨φ.app _ (F.app _ (nerveEquiv.symm (op (Skeleton.mk 1)))),
    Edge.mk (g.map φ).edge (g.map φ).src_eq
      ((g.map φ).tgt_eq.trans ((altSliceOver.forget_app_coneVertex _ _ _).trans f.src_eq)),
    Edge.mk (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ H)) ?_ ?_,
    isInvertibleEdge_of_edge_eq (f := g.map φ) rfl (hg.map φ),
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH x)⟩
  · rw [component_eq_app_σ]
    refine (homotopyEdge H x).src_eq.trans ?_
    rw [h₀]
    exact congrArg (fun v ↦ φ.app _ (F.app _ v)) (nerveEquiv.injective rfl)
  · rw [component_eq_app_σ]
    refine (homotopyEdge H x).tgt_eq.trans ?_
    rw [h₁]

end InfinityCat
