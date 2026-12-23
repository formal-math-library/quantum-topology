/-
Sums of diagrams under isomorphisms and equivalences.
-/
import Canon.InfinityCat.CompositeAlgebra.OperadicExtension.Witnesses.Cuts
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.SumTensor
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.WeakOperadicColimit
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.ColimitSkeleta.LeftFibrationSlices
import Canon.Lemmas.InfinityCat.NerveEdges
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Sums under isomorphisms and equivalences

Weak operadic colimits are kept by isomorphisms over the base.  In a sum of two diagrams over
`N(Δᵒᵖ)` each summand can be replaced by an equivalent diagram, and a pushforward of a diagram along
the only direction is equivalent to it.

## Main results

* `ComparisonTheorems.CompositeAlgebra.isWeakDeltaOperadicColimit_iff_of_isIso`
* `ComparisonTheorems.CompositeAlgebra.IsSum.congr`
* `ComparisonTheorems.CompositeAlgebra.IsAxisPushforward.areNaturallyEquivalent`
-/

namespace ComparisonTheorems.CompositeAlgebra

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

variable {n : ℕ} {C D K L : SSet.{u}}

/-! ### Isomorphisms over the base -/

/-- An isomorphism restricts to one between a simplicial subset and its preimage. -/
theorem isIso_of_preimage_le {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] {A : Y.Subcomplex}
    {B : X.Subcomplex} {g : (B : SSet.{u}) ⟶ A} (hg : g ≫ A.ι = B.ι ≫ f) (h : A.preimage f ≤ B) :
    IsIso g := by
  have : Mono g := by
    have : Mono (g ≫ A.ι) := hg ▸ inferInstance
    exact mono_of_mono g A.ι
  have : Epi g := by
    have : ∀ m, Epi (g.app m) := fun m => (epi_iff_surjective _).2 fun a => by
      have ha : f.app m ((inv f).app m a.1) = a.1 :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id f) m) a.1
      refine ⟨⟨(inv f).app m a.1, h m ?_⟩, Subtype.ext ?_⟩
      · change f.app m ((inv f).app m a.1) ∈ A.obj m
        rw [ha]
        exact a.2
      · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg m) _).trans ha
    exact NatTrans.epi_of_epi_app g
  exact isIso_of_mono_of_epi g

section

variable {p : C ⟶ NDelta.{u} n}

/-- A map `t` over the base carries active morphisms to active morphisms. -/
def activeMap (t : D ⟶ C) : (activePart (t ≫ p) : SSet.{u}) ⟶ activePart p :=
  Subcomplex.lift ((activePart (t ≫ p)).ι ≫ t) (by
    rintro m _ ⟨x, rfl⟩ e
    change NDelta.IsActiveEdge (p.app _ (C.map e.op (t.app _ x.1)))
    rw [← NatTrans.naturality_apply]
    exact x.2 e)

instance (t : D ⟶ C) [IsIso t] : IsIso (activeMap (p := p) t) :=
  isIso_of_preimage_le t (Subcomplex.lift_ι _ _) fun m x hx e => by
    change NDelta.IsActiveEdge (p.app _ (t.app _ (D.map e.op x)))
    rw [NatTrans.naturality_apply]
    exact hx e

/-- Composition of cocones with an isomorphism is one. -/
theorem isIso_postcomp {A B : SSet.{u}} (f : A ⟶ B) [IsIso f] {F : L ⟶ A} {F' : L ⟶ B}
    (h : F ≫ f = F') : IsIso (altSlice.postcomp f h) := by
  have key {A B : SSet.{u}} {f : A ⟶ B} {g : B ⟶ A} (hfg : f ≫ g = 𝟙 A) {F : L ⟶ A} {F' : L ⟶ B}
      (h : F ≫ f = F') (h' : F' ≫ g = F) :
      altSlice.postcomp f h ≫ altSlice.postcomp g h' = 𝟙 _ := by
    ext m s
    exact altSlice.obj_ext ((Category.assoc _ _ _).trans ((congrArg (s.1.1 ≫ ·) hfg).trans
      (Category.comp_id _))) ((Category.assoc _ _ _).trans ((congrArg (s.1.2 ≫ ·) hfg).trans
        (Category.comp_id _)))
  have h' : F' ≫ inv f = F := by rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact ⟨altSlice.postcomp (inv f) h', key (IsIso.hom_inv_id f) h h', key (IsIso.inv_hom_id f) h' h⟩

/-- A map `t` over the base carries the active morphisms under a diagram to those under its
image. -/
noncomputable def activeUnderMap (t : D ⟶ C) {F : L ⟶ (activePart (t ≫ p) : SSet.{u})}
    {F' : L ⟶ (activePart p : SSet.{u})} (hF : F ≫ activeMap t = F') :
    (activeUnder (t ≫ p) F : SSet.{u}) ⟶ activeUnder p F' :=
  Subcomplex.lift ((activeUnder (t ≫ p) F).ι ≫ altSlice.postcomp (activeMap t) hF) (by
    rintro m _ ⟨x, rfl⟩
    change ((altSlice.postcomp (activeMap t) hF ≫ altSlice.forget F').app m x.1).1 ∈
      (deltaUnderlying n p).obj m
    rw [altSlice.postcomp_forget]
    exact x.2)

/-- For an isomorphism `t` this is an isomorphism. -/
theorem isIso_activeUnderMap (t : D ⟶ C) [IsIso t] {F : L ⟶ (activePart (t ≫ p) : SSet.{u})}
    {F' : L ⟶ (activePart p : SSet.{u})} (hF : F ≫ activeMap t = F') :
    IsIso (activeUnderMap t hF) := by
  have := isIso_postcomp (activeMap (p := p) t) hF
  refine isIso_of_preimage_le (altSlice.postcomp (activeMap t) hF) (Subcomplex.lift_ι _ _)
    fun m x hx => ?_
  change ((altSlice.postcomp (activeMap t) hF ≫ altSlice.forget F').app m x).1 ∈
      (deltaUnderlying n p).obj m at hx
  rw [altSlice.postcomp_forget] at hx
  exact hx

/-- Weak operadic colimits are kept by isomorphisms over the base. -/
theorem isWeakDeltaOperadicColimit_iff_of_isIso [Quasicategory D] (t : D ⟶ C) [IsIso t]
    {F : cone K ⟶ (activePart (t ≫ p) : SSet.{u})} {F' : cone K ⟶ (activePart p : SSet.{u})}
    (hF : F ≫ activeMap t = F') :
    IsWeakDeltaOperadicColimit (t ≫ p) F ↔ IsWeakDeltaOperadicColimit p F' := by
  subst hF
  have := quasicategory_activeUnder (t ≫ p) F
  have := quasicategory_activeUnder (t ≫ p) (coneBase K ≫ F)
  have := isIso_activeUnderMap (p := p) t (F := F) rfl
  have := isIso_activeUnderMap (p := p) t (F := coneBase K ≫ F) rfl
  exact isEquivalence_iff_of_square rfl (isEquivalence_of_isIso (activeUnderMap t rfl))
    (isEquivalence_of_isIso (activeUnderMap t rfl))

end

/-! ### One direction -/

/-- The only isomorphisms of the simplex category are the identities. -/
theorem exists_eq_eqToHom {Y Z : (DeltaN.{u} 1)ᵒᵖ} {g : Y ⟶ Z} (h : IsIso (g.unop 0)) :
    ∃ e : Y = Z, g = eqToHom e := by
  obtain rfl : Y = Z := by
    refine Opposite.unop_injective (ULift.ext _ _ (funext fun k => ?_))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact SimplexCategory.skeletal ⟨(asIso (g.unop 0)).symm⟩
  refine ⟨rfl, Quiver.Hom.unop_inj (funext fun k => ?_)⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact SimplexCategory.eq_id_of_isIso (g.unop 0)

/-- An isomorphism of `N(Δᵒᵖ)` does not change the edges that it is composed with. -/
theorem δ_one_eq_of_isIso {σ : (NDelta.{u} 1) _⦋2⦌}
    (h : IsIso (directionMap ((NDelta.{u} 1).δ 0 σ) 0)) :
    (NDelta.{u} 1).δ 1 σ = (NDelta.{u} 1).δ 2 σ := by
  obtain ⟨X, Y, Z, f, g, rfl⟩ := ComposableArrows.mk₂_surjective σ
  obtain ⟨rfl, rfl⟩ := exists_eq_eqToHom (g := g) h
  exact (nerve.δ₁_mk₂_eq f (𝟙 Y)).trans
    ((congrArg ComposableArrows.mk₁ (Category.comp_id f)).trans (nerve.δ₂_mk₂_eq f (𝟙 Y)).symm)

variable {p : C ⟶ NDelta.{u} 1}

/-- An invertible edge lies over an isomorphism. -/
theorem isIso_directionMap {e : C _⦋1⦌} (he : IsInvertibleEdge (Edge.mk' e)) :
    IsIso (directionMap (p.app _ e) 0) := by
  obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (p.app _ e)
  have := isIso_of_isInvertibleEdge_edgeMk f
    (isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map p) hf (IsInvertibleEdge.map he p))
  exact (congrArg (fun e => IsIso (directionMap e 0)) hf).mpr ⟨(inv f).unop 0,
    congrFun (congrArg Quiver.Hom.unop (IsIso.inv_hom_id f)) 0,
    congrFun (congrArg Quiver.Hom.unop (IsIso.hom_inv_id f)) 0⟩

/-- A transformation with coCartesian components can be followed by an equivalence of diagrams,
without changing the edges over which its components lie. -/
theorem exists_transformation_of_areNaturallyEquivalent (hp : InnerFibration p)
    {a : L ⊗ Δ[1] ⟶ C} {F : L ⟶ C} (ha : ∀ l, IsCoCartesianEdge p (component a l))
    (hF : AreNaturallyEquivalent (ι₁ ≫ a) F) :
    ∃ a' : L ⊗ Δ[1] ⟶ C, ι₀ ≫ a' = ι₀ ≫ a ∧ ι₁ ≫ a' = F ∧
      ∀ l, IsCoCartesianEdge p (component a' l) ∧
        p.app _ (component a' l) = p.app _ (component a l) := by
  obtain ⟨w, w₀, rfl, hw⟩ := hF
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have := hp
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨c, c₀, c₁, hc, hσ⟩ := exists_coCartesian_comp hp w₀.symm ha fun l =>
    isCoCartesianEdge_of_isInvertibleEdge hp (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1 (hw l))
  refine ⟨c, c₀, c₁, fun l => ⟨hc l, ?_⟩⟩
  obtain ⟨σ, h₂, h₀, h₁⟩ := hσ l
  refine h₁.symm.trans ((δ_one_eq_of_isIso ?_).trans h₂)
  rw [h₀]
  exact isIso_directionMap (hw l)

/-- A map over the base that keeps the coCartesian edges keeps sums. -/
theorem IsSum.comp {r : D ⟶ NDelta.{u} 1} {t : D ⟶ C} (ht : t ≫ p = r)
    (hc : ∀ e, IsCoCartesianEdge r e → IsCoCartesianEdge p (t.app _ e)) {F G H : L ⟶ D}
    (h : IsSum r F G H) : IsSum p (F ≫ t) (G ≫ t) (H ≫ t) := by
  subst ht
  obtain ⟨a, b, rfl, rfl, hb, rfl, hab⟩ := h
  refine ⟨a ≫ t, b ≫ t, rfl, rfl, ?_, rfl, fun l => ?_⟩
  · rw [← Category.assoc, hb]
  · obtain ⟨ha', hb', h⟩ := hab l
    exact ⟨hc _ ha', hc _ hb', h⟩

/-- In a sum each summand can be replaced by an equivalent diagram. -/
theorem IsSum.congr (hp : InnerFibration p) {F F' G G' H : L ⟶ C} (h : IsSum p F G H)
    (hF : AreNaturallyEquivalent F F') (hG : AreNaturallyEquivalent G G') : IsSum p F' G' H := by
  obtain ⟨a, b, a₀, rfl, b₀, rfl, h⟩ := h
  obtain ⟨a', a₀', a₁', ha⟩ :=
    exists_transformation_of_areNaturallyEquivalent hp (fun l => (h l).1) hF
  obtain ⟨b', b₀', b₁', hb⟩ :=
    exists_transformation_of_areNaturallyEquivalent hp (fun l => (h l).2.1) hG
  refine ⟨a', b', a₀'.trans a₀, a₁', b₀'.trans b₀, b₁', fun l => ⟨(ha l).1, (hb l).1, ?_⟩⟩
  rw [(ha l).2, (hb l).2]
  exact (h l).2.2

/-- A coCartesian edge over an isomorphism is invertible. -/
theorem isInvertibleEdge_of_isIso_directionMap (hp : InnerFibration p) {e : C _⦋1⦌}
    (he : IsCoCartesianEdge p e) (h : IsIso (directionMap (p.app _ e) 0)) :
    C.IsInvertibleEdge e := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp (Edge.mk' e) he ?_
  obtain ⟨X, Y, f, hf⟩ := ComposableArrows.mk₁_surjective (p.app _ e)
  obtain ⟨rfl, rfl⟩ := exists_eq_eqToHom (g := f)
    ((congrArg (fun e => IsIso (directionMap e 0)) hf).mp h)
  exact (congrArg (NDelta.{u} 1).IsInvertibleEdge hf).mpr
    ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_edgeMk_of_isIso (𝟙 X)))

/-- A pushforward of a diagram along the only direction is equivalent to it. -/
theorem IsAxisPushforward.areNaturallyEquivalent (hp : InnerFibration p) {k : Fin 1} {F F' : L ⟶ C}
    (h : IsAxisPushforward p k F F') : AreNaturallyEquivalent F' F := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  obtain ⟨G, h₀, h₁, hG, hG'⟩ := h
  have := hp
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration p
  exact AreNaturallyEquivalent.symm ⟨G, h₀, h₁, fun l => (isInvertibleEdge_iff_edge _).2
    (isInvertibleEdge_of_isIso_directionMap hp (hG l).1 (hG' l))⟩

end ComparisonTheorems.CompositeAlgebra
