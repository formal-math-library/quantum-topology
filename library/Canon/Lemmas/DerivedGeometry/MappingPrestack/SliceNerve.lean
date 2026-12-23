import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceInitial
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SliceFibration
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.NerveLift

/-!
# Arrows out of an object of a category

In the nerve of a category the arrows out of an object are a discrete left fibration over their
ends, and the same holds for every set of them that is closed under composition with further
arrows.  So an arrow in such a set is strongly initial in it as soon as every other one factors
through it uniquely.

## Main results

* `InfinityCat.LeftLocalization.isDiscreteLeftFibration_sliceEnd`: discreteness.
* `InfinityCat.LeftLocalization.isStronglyInitial_fullSubcomplex_slice_nerve`: the criterion.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

/-- The edges of the interval. -/
theorem eq_id_or_eq_degenerate (θ : (⦋1⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    θ = 𝟙 _ ∨ θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 ∨
      θ = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 := by
  have h := θ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rcases Fin.exists_fin_two.1 ⟨θ.toOrderHom 0, rfl⟩ with h₀ | h₀ <;>
    rcases Fin.exists_fin_two.1 ⟨θ.toOrderHom 1, rfl⟩ with h₁ | h₁
  · exact Or.inr (Or.inr (SimplexCategory.Hom.ext_one_left _ _ (h₀.trans rfl) (h₁.trans rfl)))
  · exact Or.inl (SimplexCategory.Hom.ext_one_left _ _ h₀ h₁)
  · rw [h₀, h₁] at h
    exact absurd h (by decide)
  · exact Or.inr (Or.inl (SimplexCategory.Hom.ext_one_left _ _ (h₀.trans rfl) (h₁.trans rfl)))

section Segal

variable {S : SSet.{u}} [S.IsStrictSegal]

/-- Maps to a strict Segal simplicial set are equal when they agree on edges. -/
theorem hom_ext_of_edges {A : SSet.{u}} {f g : A ⟶ S}
    (h : ∀ z : A _⦋1⦌, f.app _ z = g.app _ z) : f = g := by
  have h₀ : ∀ z : A _⦋0⦌, f.app _ z = g.app _ z := fun z ↦ by
    have e : A.δ 0 (A.σ 0 z) = z := SSet.δ_comp_σ_self'_apply (by rfl) z
    rw [← e]
    exact (NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op (A.σ 0 z)).trans
      ((congrArg (S.δ 0) (h (A.σ 0 z))).trans
        (NatTrans.naturality_apply g (SimplexCategory.δ (0 : Fin 2)).op (A.σ 0 z)).symm)
  refine SSet.hom_ext fun ⟨⟨n⟩⟩ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  refine (SSet.StrictSegal.ofIsStrictSegal S).spineInjective
    (SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · exact (NatTrans.naturality_apply f _ x).symm.trans
      ((h₀ _).trans (NatTrans.naturality_apply g _ x))
  · exact (NatTrans.naturality_apply f _ x).symm.trans
      ((h _).trans (NatTrans.naturality_apply g _ x))

/-- In a strict Segal simplicial set two sides of a triangle determine the third. -/
theorem compStruct_edge_eq {a b c a' b' c' : S _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c}
    {h : SSet.Edge a c} {f' : SSet.Edge a' b'} {g' : SSet.Edge b' c'} {h' : SSet.Edge a' c'}
    (t : SSet.Edge.CompStruct f g h) (t' : SSet.Edge.CompStruct f' g' h')
    (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) : h.edge = h'.edge := by
  have e : t.simplex = t'.simplex := by
    refine (SSet.StrictSegal.ofIsStrictSegal S).spineInjective (SSet.Path.ext' fun i ↦ ?_)
    change S.map (SimplexCategory.mkOfSucc i).op _ = S.map (SimplexCategory.mkOfSucc i).op _
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · rw [show SimplexCategory.mkOfSucc (n := 2) 0 = SimplexCategory.δ 2 by decide]
      exact (t.d₂.trans hf).trans t'.d₂.symm
    · rw [show SimplexCategory.mkOfSucc (n := 2) 1 = SimplexCategory.δ 0 by decide]
      exact (t.d₀.trans hg).trans t'.d₀.symm
  rw [← t.d₁, e, t'.d₁]

variable {s : S _⦋0⦌}

omit [S.IsStrictSegal] in
/-- The simplices of the arrows out of `s`, read on the cylinder. -/
theorem whiskerLeft_sliceEval_app {n : ℕ} (y : (slice s) _⦋n⦌) {m : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj m) (z : (Δ[n] : SSet.{u}).obj m) :
    ((Δ[1] ◁ SSet.yonedaEquiv.symm y) ≫ sliceEval s).app m (t, z) =
      (sliceEval s).app m (cyl t ((SSet.yonedaEquiv.symm y).app m z)) :=
  rfl

omit [S.IsStrictSegal] in
/-- An arrow out of `s` is determined by its edge. -/
theorem eq_of_sliceEdge_eq {a b : (slice s) _⦋0⦌} (h : (sliceEdge a).edge = (sliceEdge b).edge) :
    a = b := by
  apply SSet.yonedaEquiv.symm.injective
  refine slice_hom_ext (SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨t, z⟩ ↦ ?_)
  rw [whiskerLeft_sliceEval_app, whiskerLeft_sliceEval_app]
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
  have key : ∀ c : (slice s) _⦋0⦌,
      (sliceEval s).app _ (cyl (SSet.stdSimplex.objEquiv.symm θ)
        ((SSet.yonedaEquiv.symm c).app _ z)) = S.map θ.op (sliceEdge c).edge := fun c ↦ by
    refine Eq.trans (congrArg ((sliceEval s).app _) (Prod.ext ?_ ?_))
      (NatTrans.naturality_apply (sliceEval s) θ.op (cyl arrow ((slice s).σ 0 c)))
    · exact SSet.stdSimplex.ext _ _ fun _ ↦ rfl
    · rw [SSet.yonedaEquiv_symm_zero]
      change (slice s).map _ c = (slice s).map _ ((slice s).map _ c)
      rw [← Functor.map_comp_apply]
      exact congrArg (fun f ↦ (slice s).map f c) (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  exact (key a).trans ((congrArg (S.map θ.op) h).trans (key b).symm)

/-- Two edges of the arrows out of `s` with the same ends and the same image are equal. -/
theorem eq_of_sliceEnd_eq {y y' : (slice s) _⦋1⦌} (h₁ : (slice s).δ 1 y = (slice s).δ 1 y')
    (h₀ : (slice s).δ 0 y = (slice s).δ 0 y')
    (he : (sliceEnd s).app _ y = (sliceEnd s).app _ y') : y = y' := by
  let e : SSet.Edge ((slice s).δ 1 y) ((slice s).δ 0 y) := SSet.Edge.mk y rfl rfl
  let e' : SSet.Edge ((slice s).δ 1 y) ((slice s).δ 0 y) := SSet.Edge.mk y' h₁.symm h₀.symm
  obtain ⟨t⟩ := nonempty_compStruct_upper e
  obtain ⟨t'⟩ := nonempty_compStruct_upper e'
  have hdiag : (sliceEval s).app _ (cyl arrow y) = (sliceEval s).app _ (cyl arrow y') :=
    compStruct_edge_eq t t' rfl (by rw [SSet.Edge.map_edge, SSet.Edge.map_edge]; exact he)
  apply SSet.yonedaEquiv.symm.injective
  refine slice_hom_ext (hom_ext_of_edges fun ⟨t, z⟩ ↦ ?_)
  rw [whiskerLeft_sliceEval_app, whiskerLeft_sliceEval_app]
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
  rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, SSet.yonedaEquiv_symm_app_objEquiv_symm]
  obtain h | h | h := eq_id_or_eq_degenerate θ
  · subst h
    rw [op_id, Functor.map_id_apply, Functor.map_id_apply]
    obtain h' | h' | h' : t = arrow ∨
        t = (Δ[1] : SSet.{u}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0) ∨
        t = (Δ[1] : SSet.{u}).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 1) := by
      obtain ⟨θ', rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective t
      rcases eq_id_or_eq_degenerate θ' with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
      · exact Or.inr (Or.inl (SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl))
    · subst h'
      exact hdiag
    · subst h'
      refine Eq.trans ?_ ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (endIncl_zero_sliceEval s) (op ⦋1⦌)) y).trans
          ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (endIncl_zero_sliceEval s) (op ⦋1⦌)) y').symm.trans ?_))
      · rfl
      · rfl
    · subst h'
      refine Eq.trans ?_ ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (endIncl_one_sliceEval s) (op ⦋1⦌)) y).trans
          (he.trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app (endIncl_one_sliceEval s) (op ⦋1⦌)) y').symm.trans ?_)))
      · rfl
      · rfl
  · subst h
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (fun w ↦ (sliceEval s).app _ (cyl t ((slice s).map _ w))) h₀
  · subst h
    rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
    exact congrArg (fun w ↦ (sliceEval s).app _ (cyl t ((slice s).map _ w))) h₁

variable [SSet.Quasicategory S]

/-- **The arrows out of a point of a category are a discrete left fibration over their ends.** -/
theorem isDiscreteLeftFibration_sliceEnd (s : S _⦋0⦌) :
    IsDiscreteLeftFibration (sliceEnd s) := by
  intro n t x hx
  have : HasLiftingProperty _ (sliceEnd s) :=
    (InfinityCat.leftAnodyne_vertexZero n) (sliceEnd s) (leftFibrations_sliceEnd s)
  have sq : CommSq (SSet.yonedaEquiv.symm x) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))
      (sliceEnd s) (SSet.yonedaEquiv.symm t) := ⟨SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hx.trans rfl)⟩
  obtain ⟨l, hl, hlt⟩ : ∃ l, SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ l =
      SSet.yonedaEquiv.symm x ∧ l ≫ sliceEnd s = SSet.yonedaEquiv.symm t :=
    ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  have hv : vertexOf (SSet.yonedaEquiv l) 0 = x := by
    rw [vertexOf_yonedaEquiv]
    exact (congrArg SSet.yonedaEquiv hl).trans (Equiv.apply_symm_apply _ _)
  refine ⟨SSet.yonedaEquiv l, ⟨?_, hv⟩, fun y ⟨hy, hy₀⟩ ↦ ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hlt, Equiv.apply_symm_apply]
  · have he : (sliceEnd s).app _ y = (sliceEnd s).app _ (SSet.yonedaEquiv l) := by
      rw [hy, ← SSet.yonedaEquiv_comp, hlt, Equiv.apply_symm_apply]
    have hv' : ∀ i, vertexOf y i = vertexOf (SSet.yonedaEquiv l) i := fun i ↦ by
      apply eq_of_sliceEdge_eq
      obtain ⟨t₁⟩ := nonempty_compStruct_upper (edgeOf y 0 i (Fin.zero_le i))
      obtain ⟨t₂⟩ := nonempty_compStruct_lower (edgeOf y 0 i (Fin.zero_le i))
      obtain ⟨t₁'⟩ := nonempty_compStruct_upper (edgeOf (SSet.yonedaEquiv l) 0 i (Fin.zero_le i))
      obtain ⟨t₂'⟩ := nonempty_compStruct_lower (edgeOf (SSet.yonedaEquiv l) 0 i (Fin.zero_le i))
      have hedge : (sliceEnd s).app _ (edgeOf y 0 i (Fin.zero_le i)).edge =
          (sliceEnd s).app _ (edgeOf (SSet.yonedaEquiv l) 0 i (Fin.zero_le i)).edge := by
        change (sliceEnd s).app _ ((slice s).map _ y) = (sliceEnd s).app _ ((slice s).map _ _)
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, he]
      refine (compStruct_edge_eq (SSet.Edge.CompStruct.idComp (sliceEdge (vertexOf y i))) t₂
        rfl rfl).trans (Eq.trans ?_ (compStruct_edge_eq
          (SSet.Edge.CompStruct.idComp (sliceEdge (vertexOf (SSet.yonedaEquiv l) i))) t₂'
            rfl rfl).symm)
      exact compStruct_edge_eq t₁ t₁' (congrArg (fun a ↦ (sliceEdge a).edge) (hy₀.trans hv.symm))
        hedge
    apply SSet.yonedaEquiv.symm.injective
    refine slice_hom_ext (hom_ext_of_edges fun ⟨t, z⟩ ↦ ?_)
    rw [whiskerLeft_sliceEval_app, whiskerLeft_sliceEval_app]
    refine congrArg (fun w ↦ (sliceEval s).app _ (cyl t w)) ?_
    obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective z
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, SSet.yonedaEquiv_symm_app_objEquiv_symm]
    refine eq_of_sliceEnd_eq ?_ ?_ ?_
    · rw [← vertexOf_zero_one, ← vertexOf_zero_one, vertexOf_map, vertexOf_map, hv']
    · rw [← vertexOf_zero_self ((slice s).δ 0 _), vertexOf_δ, vertexOf_map,
        ← vertexOf_zero_self ((slice s).δ 0 _), vertexOf_δ, vertexOf_map, hv']
    · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, he]

/-- Arrows out of a point of a category that are closed under composition with further arrows are
a discrete left fibration over their ends. -/
theorem isDiscreteLeftFibration_fullSubcomplex_sliceEnd {P : Set ((slice s) _⦋0⦌)}
    (hP : ∀ {a b : (slice s) _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P) :
    IsDiscreteLeftFibration ((fullSubcomplex _ P).ι ≫ sliceEnd s) := by
  intro n t x hx
  obtain ⟨y, ⟨hy, hy₀⟩, huniq⟩ := isDiscreteLeftFibration_sliceEnd s n t x.1 hx
  have hmem : y ∈ (fullSubcomplex _ P).obj (op ⦋n⦌) := fun v ↦ by
    obtain ⟨i, rfl⟩ : ∃ i, SimplexCategory.const ⦋0⦌ ⦋n⦌ i = v :=
      ⟨v.toOrderHom 0, SimplexCategory.Hom.ext_zero_left _ _⟩
    exact hP (edgeOf y 0 i (Fin.zero_le i))
      (hy₀.symm ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2)
  exact ⟨⟨y, hmem⟩, ⟨hy, Subtype.ext hy₀⟩, fun y' ⟨hy', hy₀'⟩ ↦
    Subtype.ext (huniq y'.1 ⟨hy', congrArg Subtype.val hy₀'⟩)⟩

end Segal

/-- Composing equal edges of a nerve with a morphism gives equal edges. -/
theorem mk₁_comp_congr {D : Type u} [Category.{v} D] {x a b b' : D} (p : x ⟶ a) {g : a ⟶ b'}
    {f : a ⟶ b} (h : ComposableArrows.mk₁ g = ComposableArrows.mk₁ f) :
    ComposableArrows.mk₁ (p ≫ g) = ComposableArrows.mk₁ (p ≫ f) := by
  obtain ⟨-, rfl, -⟩ := (mk₁_eq_mk₁_iff _ _).1 h
  rw [mk₁_injective h]

/-- **Factorisations give initiality.** An arrow in a set of arrows out of an object of a
category, closed under composition with further arrows, is strongly initial in it as soon as
every arrow in the set factors through it uniquely. -/
theorem isStronglyInitial_fullSubcomplex_slice_nerve {D : Type u} [Category.{v} D]
    {s : (nerve D) _⦋0⦌} {P : Set ((slice s) _⦋0⦌)}
    (hP : ∀ {a b : (slice s) _⦋0⦌}, SSet.Edge a b → a ∈ P → b ∈ P) (c : (slice s) _⦋0⦌)
    (hc : c ∈ P)
    (h : ∀ t ∈ P, ∃! f : nerveEquiv ((sliceEnd s).app _ c) ⟶ nerveEquiv ((sliceEnd s).app _ t),
      nerve.homEquiv (sliceEdge c) ≫ f = nerve.homEquiv (sliceEdge t)) :
    IsStronglyInitial (X := (fullSubcomplex (slice s) P : SSet.{max u v}))
      ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩ := by
  have hq := isDiscreteLeftFibration_fullSubcomplex_sliceEnd hP
  have k : ∀ {a b : (nerve D) _⦋0⦌} (E : SSet.Edge a b),
      ComposableArrows.mk₁ (nerve.homEquiv E) = E.edge := fun E ↦
    (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
  have hcomp : ∀ {a b : (slice s) _⦋0⦌} (e : SSet.Edge a b),
      nerve.homEquiv (sliceEdge a) ≫ nerve.homEquiv (e.map (sliceEnd s)) =
        nerve.homEquiv (sliceEdge b) := fun e ↦ homEquiv_sliceEdge_comp (𝟙 _) e
  have hx : ((fullSubcomplex (slice s) P).ι ≫ sliceEnd s).app _
      (⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩ : (fullSubcomplex (slice s) P : SSet) _⦋0⦌) =
      nerveEquiv.symm (nerveEquiv ((sliceEnd s).app _ c)) := by
    exact (ComposableArrows.ext₀ rfl)
  refine (IsDiscreteLeftFibration.isStronglyInitial_iff.{v, u} (D := D) hq _ _ hx).2
    fun t b ht ↦ ?_
  obtain rfl : b = nerveEquiv ((sliceEnd s).app _ t.1) :=
    nerveEquiv.symm.injective (ht.symm.trans (ComposableArrows.ext₀ rfl))
  obtain ⟨f, hf, huniq⟩ := h t.1 ((vertex_mem_fullSubcomplex_iff _).1 t.2)
  obtain ⟨y, ⟨hy, hy₀⟩, -⟩ := hq 1 (ComposableArrows.mk₁ f)
    ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩
    (ComposableArrows.ext₀ rfl)
  rw [vertexOf_zero_one] at hy₀
  refine ⟨f, ⟨y, hy, hy₀, Subtype.ext (eq_of_sliceEdge_eq ?_)⟩, ?_⟩
  · let e : SSet.Edge c ((slice s).δ 0 y.1) := SSet.Edge.mk y.1 (congrArg Subtype.val hy₀) rfl
    have he : ComposableArrows.mk₁ (nerve.homEquiv (e.map (sliceEnd s))) =
        ComposableArrows.mk₁ f := (k _).trans hy
    change (sliceEdge ((slice s).δ 0 y.1)).edge = _
    rw [← k, ← hcomp e, ← k (sliceEdge t.1), ← hf]
    exact mk₁_comp_congr _ he
  · rintro f' ⟨e, he, he₁, he₀⟩
    let E : SSet.Edge c t.1 :=
      SSet.Edge.mk e.1 (congrArg Subtype.val he₁) (congrArg Subtype.val he₀)
    have hf' : nerve.homEquiv (E.map (sliceEnd s)) = f' := mk₁_injective ((k _).trans he)
    exact huniq f' (hf' ▸ hcomp E)

end InfinityCat.LeftLocalization
