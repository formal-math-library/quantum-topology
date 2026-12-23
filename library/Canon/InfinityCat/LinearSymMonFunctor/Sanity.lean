import Canon.InfinityCat.LinearSymMonFunctor
import Canon.InfinityCat.EquivalentOver.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.Lemmas.FurtherTheory.ConicalExcision.ContractibleTarget
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalentOverFibre
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.ModuleCategory.SectionEquivalence
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.FurtherNotions.SymMonTransformation

/-!
# Tests for linear symmetric monoidal functors

Between symmetric monoidal infinity-categories that receive symmetric monoidal functors `s` and
`t`, the linear functors are the symmetric monoidal functors `F` with an equivalence from `s ≫ F`
to `t` in the infinity-category of symmetric monoidal functors.  Over the point every symmetric
monoidal functor is linear, and a homomorphism of commutative monoids under `K` is linear exactly
when it commutes with the homomorphisms from `K`.

The identity is linear, linear functors compose, and every symmetric monoidal functor is linear
from a structure to the one it induces.  On the symmetric monoidal poset of truth values the
identity is not linear from the identity structure to the trivial one, while the trivial functor
is, and a map commuting with the structures is not linear if it is not symmetric monoidal.
-/

namespace InfinityCat.LinearSymMonFunctorSanity

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open EquivalentOverSanity FurtherTheory SymmetricMonoidalSanity

variable {A C D : SSet.{u}}

/-- The identity is linear over any base. -/
theorem isLinearSymMonFunctor_id (p : C ⟶ NFin.{u}) [InnerFibration p] (s : A ⟶ C) :
    IsLinearSymMonFunctor p p s s (𝟙 C) :=
  ⟨isSymMonFunctor_id p, by rw [Category.comp_id]; exact areNaturallyEquivalentOver_refl p s⟩

/-- A linear functor is symmetric monoidal, and the two structure maps lie over the same map to
pointed finite sets. -/
theorem comp_proj_of_isLinear {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {s : A ⟶ C} {t : A ⟶ D}
    {F : C ⟶ D} (h : IsLinearSymMonFunctor p q s t F) :
    IsSymMonFunctor p q F ∧ s ≫ p = t ≫ q := by
  refine ⟨h.1, ?_⟩
  rw [← comp_eq_of_areNaturallyEquivalentOver h.2, Category.assoc, h.1.1]

/-- A symmetric monoidal functor is linear from a structure to the one it induces. -/
theorem isLinear_self_comp {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} [InnerFibration q] {F : C ⟶ D}
    (h : IsSymMonFunctor p q F) (s : A ⟶ C) :
    IsLinearSymMonFunctor p q s (s ≫ F) F :=
  ⟨h, areNaturallyEquivalentOver_refl q _⟩

/-- The trivial functor on truth values is linear from the identity to the trivial structure. -/
theorem isLinear_constFamily_false :
    IsLinearSymMonFunctor PropFam.proj.{u} PropFam.proj (𝟙 _) (nerveMap (constFamily False))
      (nerveMap (constFamily False)) := by
  have : InnerFibration PropFam.proj.{u} := innerFibration_nerveMap PropFam.index
  exact ⟨isSymMonFunctor_nerveMap_constFamily_false,
    by rw [Category.id_comp]; exact areNaturallyEquivalentOver_refl _ _⟩

/-- The identity of truth values is not linear from the identity to the trivial structure: true
is not false. -/
theorem not_isLinear_id :
    ¬ IsLinearSymMonFunctor PropFam.proj.{u} PropFam.proj (𝟙 _) (nerveMap (constFamily False))
      (𝟙 _) := by
  rintro ⟨-, h⟩
  have h' : AreNaturallyEquivalentOver (nerveMap PropFam.index.{u})
      (nerveMap (𝟭 PropFam.{u})) (nerveMap (constFamily False)) := h
  obtain ⟨e, he⟩ := (areNaturallyEquivalentOver_nerveMap_iff PropFam.index).1 h'
  obtain ⟨w, hm⟩ := he (PropFam.of fun _ : Fin 1 => True)
  exact (e.hom.app (PropFam.of fun _ : Fin 1 => True)).2 (0 : Fin 1) (0 : Fin 1)
    ((congrFun hm (0 : Fin 1)).trans (FinPtd.eqToHom_apply w (0 : Fin 1))) trivial

/-- The functor that makes every proposition true is not linear, although it commutes with the
structures: it is not symmetric monoidal. -/
theorem not_isLinear_constFamily_true :
    ¬ IsLinearSymMonFunctor PropFam.proj.{u} PropFam.proj (𝟙 _) (nerveMap (constFamily True))
      (nerveMap (constFamily True)) :=
  fun h => not_isSymMonFunctor_nerveMap_constFamily_true h.1

/-- Two structures can lie over the same map to pointed finite sets without the identity
being linear from one to the other. -/
theorem exists_id_not_linear :
    ∃ (A C : SSet.{u}) (p : C ⟶ NFin.{u}) (s t : A ⟶ C), InnerFibration p ∧ s ≫ p = t ≫ p ∧
      ¬ IsLinearSymMonFunctor p p s t (𝟙 C) :=
  ⟨_, _, PropFam.proj, 𝟙 _, nerveMap (constFamily False),
    innerFibration_nerveMap PropFam.index,
    (Category.id_comp _).trans (isSymMonFunctor_nerveMap_constFamily_false.1).symm,
    not_isLinear_id⟩

/-- A map over pointed finite sets need not be linear towards the structure that it induces. -/
theorem exists_induced_not_linear :
    ∃ (A C D : SSet.{u}) (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u}) (s : A ⟶ C) (F : C ⟶ D),
      InnerFibration q ∧ F ≫ q = p ∧ ¬ IsLinearSymMonFunctor p q s (s ≫ F) F :=
  ⟨_, _, _, PropFam.proj, PropFam.proj, 𝟙 _, nerveMap (constFamily True),
    innerFibration_nerveMap PropFam.index, rfl,
    fun h => not_isSymMonFunctor_nerveMap_constFamily_true h.1⟩

/-! ### The notion of the literature -/

/-- An invertible edge of the infinity-category of symmetric monoidal functors is an equivalence
over pointed finite sets. -/
theorem areNaturallyEquivalentOver_of_edge {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}}
    [InnerFibration q] {x y : (FunTensor p q : SSet.{u}) _⦋0⦌} {e : Edge x y}
    (he : IsInvertibleEdge e) :
    AreNaturallyEquivalentOver q ((homVertexEquiv C D).symm x.1)
      ((homVertexEquiv C D).symm y.1) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory D := quasicategory_of_innerFibration q
  obtain ⟨f, hf⟩ := SSet.yonedaEquiv.surjective e.edge
  have hx : (homVertexEquiv C D).symm x.1 ≫ q = p :=
    ((vertex_mem_fullSubcomplex_iff _).1 x.2.2).1
  have hend (i : Fin 2) : (homVertexEquiv C D).symm
      ((f ≫ (FunTensor p q).ι).app _ (stdSimplex.obj₀Equiv.symm i)) =
        lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          MonoidalClosed.uncurry (f ≫ (FunTensor p q).ι) :=
    homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _
  have hq : (f ≫ (FunTensor p q).ι) ≫ (ihom C).map q =
      SSet.const (homVertexEquiv C NFin.{u} p) := by
    ext d z
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (f.app d z).2.1
    refine hθ.symm.trans ?_
    exact congrArg (fun ψ : d.unop ⟶ ⦋0⦌ => ((ihom C).obj NFin.{u}).map ψ.op _)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        Subsingleton.elim (α := Fin 1) _ _)))
  refine areNaturallyEquivalentOver_of_transformation
    (MonoidalClosed.uncurry (f ≫ (FunTensor p q).ι)) ?_ ?_ ?_ ?_
  · rw [← e.src_eq, ← hf, (FurtherNotions.δ_yonedaEquiv_interval f).1]
    exact (hend 0).symm
  · rw [← e.tgt_eq, ← hf, (FurtherNotions.δ_yonedaEquiv_interval f).2]
    exact (hend 1).symm
  · rw [← MonoidalClosed.uncurry_natural_right, hq, hx]
    exact MonoidalClosed.uncurry_curry (fst C Δ[1] ≫ p)
  · have h := isInvertibleTransformation_uncurry (f := e.map (FunTensor p q).ι)
      (he.map _).nonempty_invStruct
    have hf' : SSet.yonedaEquiv.symm (e.map (FunTensor p q).ι).edge = f ≫ (FunTensor p q).ι :=
      SSet.yonedaEquiv.symm_apply_eq.2
        ((congrArg ((FunTensor p q).ι.app _) hf.symm).trans (SSet.yonedaEquiv_comp _ _).symm)
    rwa [hf'] at h

/-- **The notion of the literature.**  Let `r`, `p` and `q` be symmetric monoidal
infinity-categories and `s` and `t` symmetric monoidal functors from the first to the other two.
A map `F` is linear exactly when it is a symmetric monoidal functor and `s` followed by `F` is
equivalent to `t` in the infinity-category of symmetric monoidal functors. -/
theorem isLinearSymMonFunctor_iff_exists_edge {r : A ⟶ NFin.{u}} {p : C ⟶ NFin.{u}}
    {q : D ⟶ NFin.{u}} [IsSymmetricMonoidal r] [IsSymmetricMonoidal p] [IsSymmetricMonoidal q]
    {s : A ⟶ C} {t : A ⟶ D} (hs : IsSymMonFunctor r p s) (ht : IsSymMonFunctor r q t)
    (F : C ⟶ D) :
    IsLinearSymMonFunctor p q s t F ↔ ∃ hF : IsSymMonFunctor p q F,
      ∃ e : Edge (X := (FunTensor r q : SSet.{u}))
        ⟨homVertexEquiv A D (s ≫ F), homVertexEquiv_mem_funTensor (isSymMonFunctor_comp hs hF)⟩
        ⟨homVertexEquiv A D t, homVertexEquiv_mem_funTensor ht⟩, IsInvertibleEdge e := by
  have := innerFibration q
  constructor
  · rintro ⟨hF, h⟩
    refine ⟨hF, exists_invertible_edge_funTensor ?_⟩
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨hF, e, he⟩
    have h := areNaturallyEquivalentOver_of_edge he
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    exact ⟨hF, h⟩

/-- The source of an inner fibration over pointed finite sets is an infinity-category. -/
theorem quasicategory_total {q : D ⟶ NFin.{u}} [InnerFibration q] : Quasicategory D :=
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  quasicategory_of_innerFibration q

/-- If `s` is a symmetric monoidal functor and `F` is linear from `s` to `t`, then `t` is a
symmetric monoidal functor as well. -/
theorem isSymMonFunctor_of_isLinear {r : A ⟶ NFin.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) {s : A ⟶ C} {t : A ⟶ D} {F : C ⟶ D}
    (hs : IsSymMonFunctor r p s) (h : IsLinearSymMonFunctor p q s t F) :
    IsSymMonFunctor r q t := by
  refine ⟨(comp_proj_of_isLinear h).2.symm.trans hs.1, fun e he => ?_⟩
  exact (h.2.isCoCartesianEdge_app_iff hq.1 e).1 (h.1.2 _ (hs.2 e he))

/-- Linearity depends on the second structure only up to equivalence. -/
theorem isLinearSymMonFunctor_congr_right {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} {s : A ⟶ C}
    {t t' : A ⟶ D} {F : C ⟶ D} (h : AreNaturallyEquivalentOver q t t') :
    IsLinearSymMonFunctor p q s t F ↔ IsLinearSymMonFunctor p q s t' F := by
  have := h.innerFibration
  have := quasicategory_total (q := q)
  exact and_congr_right fun _ => ⟨fun k => LanglandsSpectral.areNaturallyEquivalentOver_trans k h,
    fun k => LanglandsSpectral.areNaturallyEquivalentOver_trans k
      (LanglandsSpectral.areNaturallyEquivalentOver_symm h)⟩

/-- Linear functors compose. -/
theorem isLinearSymMonFunctor_comp {E : SSet.{u}} {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}}
    {r : E ⟶ NFin.{u}} {s : A ⟶ C} {t : A ⟶ D} {w : A ⟶ E} {F : C ⟶ D} {G : D ⟶ E}
    (hF : IsLinearSymMonFunctor p q s t F) (hG : IsLinearSymMonFunctor q r t w G) :
    IsLinearSymMonFunctor p r s w (F ≫ G) := by
  have := hG.2.innerFibration
  have := quasicategory_total (q := r)
  refine ⟨isSymMonFunctor_comp hF.1 hG.1, ?_⟩
  rw [← Category.assoc]
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans
    (hF.2.comp_of_comm G (𝟙 _) (by rw [hG.1.1, Category.comp_id])) hG.2

/-! ### Over the point -/

/-- Two symmetric monoidal functors out of the point are equivalent. -/
theorem areNaturallyEquivalentOver_of_point {q : D ⟶ NFin.{u}} [h : IsSymmetricMonoidal q]
    {s t : NFin.{u} ⟶ D} (hs : IsSymMonFunctor (𝟙 _) q s) (ht : IsSymMonFunctor (𝟙 _) q t) :
    AreNaturallyEquivalentOver q s t := by
  have hq := h.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let α : (Functor.const FinPtd.{u}).obj (FinPtd.of 0) ⟶ 𝟭 FinPtd.{u} :=
    { app := fun _ => fun i : Fin 0 => i.elim0
      naturality := fun _ _ _ => funext fun i : Fin 0 => i.elim0 }
  let N : NFin.{u} ⊗ Δ[1] ⟶ NFin.{u} := nerveHomotopy α
  have n₀ : ι₀ ≫ N = SSet.const (NFin.pt 0) :=
    (ι₀_nerveHomotopy α).trans (nerveMap_const (FinPtd.of 0))
  have n₁ : ι₁ ≫ N = 𝟙 NFin.{u} := ι₁_nerveHomotopy α
  have edges {r : NFin.{u} ⟶ D} (hr : IsSymMonFunctor (𝟙 _) q r) (k : NFin.{u} _⦋0⦌) :
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ N ≫ r)) :=
    hr.2 _ (isCoCartesianEdge_id (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ N)))
  have mem {r : NFin.{u} ⟶ D} (hr : IsSymMonFunctor (𝟙 _) q r) :
      r.app _ (NFin.pt 0) ∈ (fibre q (NFin.pt 0)).obj (op ⦋0⦌) := by
    rw [vertex_mem_fibre_iff, ← NatTrans.comp_app_apply, hr.1]
    rfl
  have key := hq.areNaturallyEquivalentOver_ends (N ≫ s) (N ≫ t)
    (by rw [Category.assoc, Category.assoc, hs.1, ht.1]) (edges hs) (edges ht)
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, n₀, n₁,
    Category.id_comp, Category.id_comp, SSet.const_comp, SSet.const_comp] at key
  let x : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌ := ⟨_, mem hs⟩
  let y : (fibre q (NFin.pt 0) : SSet.{u}) _⦋0⦌ := ⟨_, mem ht⟩
  obtain ⟨E, -, hE, -, G, h₁, -⟩ := h.segal 0
  have e : (SSet.const x : NFin.{u} ⟶ _) ≫ Limits.Pi.lift E = SSet.const y ≫ Limits.Pi.lift E :=
    Limits.Pi.hom_ext _ _ fun i => i.elim0
  have hx := h₁.comp_left (SSet.const x : NFin.{u} ⟶ _)
  have hy := h₁.comp_left (SSet.const y : NFin.{u} ⟶ _)
  rw [Category.comp_id, ← Category.assoc] at hx hy
  rw [e] at hx
  exact key (hx.trans hy.symm).comp_fibre_ι

/-- Over the point, the initial symmetric monoidal infinity-category, every symmetric monoidal
functor is linear. -/
theorem isLinear_over_point_iff {p : C ⟶ NFin.{u}} {q : D ⟶ NFin.{u}} [IsSymmetricMonoidal q]
    {s : NFin.{u} ⟶ C} {t : NFin.{u} ⟶ D} (hs : IsSymMonFunctor (𝟙 _) p s)
    (ht : IsSymMonFunctor (𝟙 _) q t) (F : C ⟶ D) :
    IsLinearSymMonFunctor p q s t F ↔ IsSymMonFunctor p q F :=
  ⟨fun h => h.1, fun h => ⟨h, areNaturallyEquivalentOver_of_point (isSymMonFunctor_comp hs h) ht⟩⟩

/-- Linear functors need not commute with the structures on the nose: some symmetric monoidal
infinity-category, equivalent to the point and with two objects, receives two different symmetric
monoidal functors from the point, and its identity is linear from the first to the second. -/
theorem exists_isLinear_id_of_ne :
    ∃ (C : SSet.{u}) (p : C ⟶ NFin.{u}) (s t : NFin.{u} ⟶ C), IsSymmetricMonoidal p ∧
      IsSymMonFunctor (𝟙 _) p s ∧ IsSymMonFunctor (𝟙 _) p t ∧ s ≠ t ∧
        IsLinearSymMonFunctor p p s t (𝟙 C) := by
  let s (b : Bool) : NFin.{u} ⟶ CodiscreteTarget.target (ULift.{u} Bool) :=
    CodiscreteTarget.homOver (𝟙 _) fun _ => ⟨b⟩
  have hs (b : Bool) : IsSymMonFunctor (𝟙 _) (CodiscreteTarget.proj _) (s b) :=
    (CodiscreteTarget.isSymMonFunctor_iff _ _).2 (CodiscreteTarget.homOver_proj _ _)
  refine ⟨_, CodiscreteTarget.proj _, s false, s true, inferInstance, hs false, hs true,
    fun h => ?_, (isLinear_over_point_iff (hs false) (hs true) _).2 (isSymMonFunctor_id _)⟩
  have h0 := congrArg (fun r => (CodiscreteTarget.val (r.app _ (NFin.pt 0)).2).down) h
  rw [CodiscreteTarget.val_homOver, CodiscreteTarget.val_homOver] at h0
  exact Bool.false_ne_true h0

/-- It is not enough that the two structures agree on underlying objects or after forgetting the
base: the families `(True, False)` and `(False, True)` have the same members up to exchange, but
the identity of truth values is not linear from the first to the second. -/
theorem not_isLinear_exchange :
    ¬ IsLinearSymMonFunctor PropFam.proj.{0} PropFam.proj
      (nerveMap ((Functor.const (Fin 1)).obj (PropFam.of.{0} fun i : Fin 2 => i = 0)))
      (nerveMap ((Functor.const (Fin 1)).obj (PropFam.of.{0} fun i : Fin 2 => i = 1))) (𝟙 _) :=
  fun h => not_areNaturallyEquivalentOver_const_exchange
    (by simpa only [Category.comp_id] using h.2)

/-! ### Commutative monoids -/

section Monoids

variable {M N K : Type u} [CommMonoid M] [CommMonoid N] [CommMonoid K]

/-- Commutative monoids under `K` are algebras over it: a homomorphism `f` of commutative monoids
is linear over `K` exactly when it commutes with the homomorphisms `s` and `t` from `K`. -/
theorem isLinear_monoidHom_iff (s : K →* M) (t : K →* N) (f : M →* N) :
    IsLinearSymMonFunctor (A := nerve (monoidFunctor K).Elements)
        (nerveMap (CategoryOfElements.π (monoidFunctor M)))
        (nerveMap (CategoryOfElements.π (monoidFunctor N)))
        (nerveMap (CategoryOfElements.map (monoidFunctorMap s)))
        (nerveMap (CategoryOfElements.map (monoidFunctorMap t)))
        (nerveMap (CategoryOfElements.map (monoidFunctorMap f))) ↔ f.comp s = t := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨e, he⟩ := (areNaturallyEquivalentOver_nerveMap_iff
      (CategoryOfElements.π (monoidFunctor N)) (F := CategoryOfElements.map (monoidFunctorMap s) ⋙
        CategoryOfElements.map (monoidFunctorMap f))
      (G := CategoryOfElements.map (monoidFunctorMap t))).1 h
    ext x
    let a : (monoidFunctor K).Elements := ⟨FinPtd.of 1, fun _ => x⟩
    obtain ⟨h₁, h₂⟩ := he a
    have h₃ := (e.hom.app a).2
    have h₄ : (e.hom.app a).1 = 𝟙 (FinPtd.of.{u} 1) := h₂
    rw [h₄] at h₃
    exact congrFun ((ConcreteCategory.congr_hom ((monoidFunctor N).map_id a.1) _).symm.trans h₃)
      (0 : Fin 1)
  · rintro rfl
    have := isSymmetricMonoidal_monoid N
    have := innerFibration (C := nerve (monoidFunctor N).Elements)
      (nerveMap (CategoryOfElements.π (monoidFunctor N)))
    exact isLinear_self_comp (isSymMonFunctor_monoidHom f) _

end Monoids

end InfinityCat.LinearSymMonFunctorSanity
