import Canon.CategoryTheory.Presentable.DGCategory.Coherence
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The laws of a tensor product and of an action

A product `C × C ⟶ C` and an action `C × M ⟶ M` of infinity-categories come with natural
transformations for associativity and for the unit.  Here are the laws that tie these together:
Mac Lane's pentagon and triangle.  They are equations between natural transformations up to
homotopy, stated for families of objects, that is for functors `K ⟶ C` out of any `K`.  For single
objects they give the laws in the homotopy category.

## Main definitions

* `ComplementaryLemmas.ActionLaws`: the pentagon and the triangle of an action.

## Main results

* `ComplementaryLemmas.isCoherent_of_actionLaws`: the laws hold in the homotopy category.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace ComplementaryLemmas

/-- **The laws of an action** `C × M ⟶ M`, written `a · m`, of an infinity-category `C` with a
product `a ⊗ b` and a unit.  Given are the associativity transformation
`(a ⊗ b) ⊗ c ⟶ a ⊗ (b ⊗ c)` and the right unit transformation `a ⊗ 1 ⟶ a` of the product, and the
transformations `(a ⊗ b) · m ⟶ a · (b · m)` and `1 · m ⟶ m` of the action.  The laws are the
pentagon for `a`, `b`, `c`, `m` and the triangle for `a`, `1`, `m`.  For the action of `C` on itself
they are the laws of a monoidal category. -/
class ActionLaws {C M : SSet.{u}} {tensor : C ⊗ C ⟶ C} {unit : C _⦋0⦌} {act : C ⊗ M ⟶ M}
    (associator : Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor) (C ◁ tensor ≫ tensor))
    (rightUnitor : Homotopy (lift (𝟙 C) (const unit) ≫ tensor) (𝟙 C))
    (actAssociator : Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act))
    (actUnitor : Homotopy (lift (const unit) (𝟙 M) ≫ act) (𝟙 M)) : Prop where
  /-- The two ways from `((a ⊗ b) ⊗ c) · m` to `a · (b · (c · m))` agree: `p` followed by `q` has
  three arrows, `r` has two, and their composites are equal. -/
  pentagon {K : SSet.{u}} (a b c : K ⟶ C) (m : K ⟶ M) : ∃ p q r : K ⊗ Δ[2] ⟶ M,
    K ◁ stdSimplex.δ 2 ≫ p =
      lift (lift a (lift b c) ▷ Δ[1] ≫ associator.h) (fst K Δ[1] ≫ m) ≫ act ∧
    K ◁ stdSimplex.δ 0 ≫ p = lift a (lift (lift b c ≫ tensor) m) ▷ Δ[1] ≫ actAssociator.h ∧
    K ◁ stdSimplex.δ 2 ≫ q = K ◁ stdSimplex.δ 1 ≫ p ∧
    K ◁ stdSimplex.δ 0 ≫ q =
      lift (fst K Δ[1] ≫ a) (lift b (lift c m) ▷ Δ[1] ≫ actAssociator.h) ≫ act ∧
    K ◁ stdSimplex.δ 2 ≫ r = lift (lift a b ≫ tensor) (lift c m) ▷ Δ[1] ≫ actAssociator.h ∧
    K ◁ stdSimplex.δ 0 ≫ r = lift a (lift b (lift c m ≫ act)) ▷ Δ[1] ≫ actAssociator.h ∧
    K ◁ stdSimplex.δ 1 ≫ r = K ◁ stdSimplex.δ 1 ≫ q
  /-- The two ways from `(a ⊗ 1) · m` to `a · m` agree. -/
  triangle {K : SSet.{u}} (a : K ⟶ C) (m : K ⟶ M) : ∃ p : K ⊗ Δ[2] ⟶ M,
    K ◁ stdSimplex.δ 2 ≫ p = lift a (lift (const unit) m) ▷ Δ[1] ≫ actAssociator.h ∧
    K ◁ stdSimplex.δ 0 ≫ p = lift (fst K Δ[1] ≫ a) (m ▷ Δ[1] ≫ actUnitor.h) ≫ act ∧
    K ◁ stdSimplex.δ 1 ≫ p = lift (a ▷ Δ[1] ≫ rightUnitor.h) (fst K Δ[1] ≫ m) ≫ act

/-- A strict action satisfies the laws: all its transformations are identities. -/
theorem ActionLaws.of_strict {C M : SSet.{u}} {tensor : C ⊗ C ⟶ C} {unit : C _⦋0⦌}
    {act : C ⊗ M ⟶ M}
    {associator : Homotopy ((α_ C C C).inv ≫ tensor ▷ C ≫ tensor) (C ◁ tensor ≫ tensor)}
    {rightUnitor : Homotopy (lift (𝟙 C) (const unit) ≫ tensor) (𝟙 C)}
    {actAssociator : Homotopy ((α_ C C M).inv ≫ tensor ▷ M ≫ act) (C ◁ act ≫ act)}
    {actUnitor : Homotopy (lift (const unit) (𝟙 M) ≫ act) (𝟙 M)}
    (h₁ : associator.h = fst _ _ ≫ C ◁ tensor ≫ tensor) (h₂ : rightUnitor.h = fst _ _ ≫ 𝟙 C)
    (h₃ : actAssociator.h = fst _ _ ≫ C ◁ act ≫ act) (h₄ : actUnitor.h = fst _ _ ≫ 𝟙 M) :
    ActionLaws associator rightUnitor actAssociator actUnitor := by
  rw [Category.comp_id] at h₂ h₄
  have e {K : SSet.{u}} (a b : K ⟶ C) (m : K ⟶ M) :
      lift (lift a b ≫ tensor) m ≫ act = lift a (lift b m ≫ act) ≫ act := by
    have h := lift a (lift b m) ≫= actAssociator.h₀
    rw [h₃, ← Category.assoc ι₀, ι₀_fst, Category.id_comp] at h
    simpa using h.symm
  have e' {K : SSet.{u}} (m : K ⟶ M) : lift (const unit) m ≫ act = m := by
    have h := m ≫= actUnitor.h₀
    rw [h₄, ι₀_fst, comp_lift_assoc] at h
    simpa using h.symm
  have l {K : SSet.{u}} (a : K ⟶ C) (m : K ⟶ M) :
      lift (fst K Δ[1] ≫ a) (fst K Δ[1] ≫ m) ≫ act = fst K Δ[1] ≫ lift a m ≫ act :=
    (comp_lift_assoc _ _ _ _).symm
  constructor
  · intro K a b c m
    let p : K ⊗ Δ[2] ⟶ M := fst K Δ[2] ≫ lift a (lift b (lift c m ≫ act) ≫ act) ≫ act
    exact ⟨p, p, p, by simp [p, h₁, l, e], by simp [p, h₃, e], by simp [p], by simp [p, h₃, l],
      by simp [p, h₃, e], by simp [p, h₃], rfl⟩
  · intro K a m
    exact ⟨fst K Δ[2] ≫ lift a m ≫ act, by simp [h₃, e'], by simp [h₄, l], by simp [h₂, l]⟩

section HomotopyCategory

open AdditionalLemmas

variable {C M X Y : SSet.{u}}

/-- The edge of `Y` given by a map from the product of a point and an interval. -/
def edgeOfMap (h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Y) : Y _⦋1⦌ :=
  yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ h)

/-- Two sides of a triangle compose to the third one in the homotopy category. -/
theorem exists_edgeClass_comp {x y z : Y _⦋0⦌} (e : Edge x y) (f : Edge y z)
    (p : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ Y) (h₂ : edgeOfMap (Δ[0] ◁ stdSimplex.δ 2 ≫ p) = e.edge)
    (h₀ : edgeOfMap (Δ[0] ◁ stdSimplex.δ 0 ≫ p) = f.edge) :
    ∃ g : Edge x z, g.edge = edgeOfMap (Δ[0] ◁ stdSimplex.δ 1 ≫ p) ∧
      edgeClass e ≫ edgeClass f = edgeClass g := by
  let σ : Y _⦋2⦌ := yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ p)
  have hσ (i : Fin 3) : Y.δ i σ = edgeOfMap (Δ[0] ◁ stdSimplex.δ i ≫ p) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, edgeOfMap]
    congr 1
  have h1 : Y.δ 1 (Y.δ 1 σ) = x := by
    rw [← e.src_eq, ← h₂, ← hσ]
    exact Y.δ_comp_δ_self_apply (i := 1) σ
  have h0 : Y.δ 0 (Y.δ 1 σ) = z := by
    rw [← f.tgt_eq, ← h₀, ← hσ]
    exact (Y.δ_comp_δ_self_apply (i := 0) σ).symm
  exact ⟨.mk (Y.δ 1 σ) h1 h0, hσ 1, edgeClass_comp (.mk σ ((hσ 2).trans h₂) ((hσ 0).trans h₀) rfl)⟩

/-- The edge that a homotopy has at a point is its component there. -/
theorem edgeOfMap_component {f g : X ⟶ Y} (H : Homotopy f g) (k : Δ[0] ⟶ X) :
    edgeOfMap (k ▷ Δ[1] ≫ H.h) = (H.component (yonedaEquiv k)).edge := by
  obtain ⟨x, rfl⟩ := yonedaEquiv.symm.surjective k
  rw [yonedaEquiv.apply_symm_apply]
  refine congrArg (fun z => (yonedaEquiv.symm x ▷ Δ[1] ≫ H.h).app (op ⦋1⦌) z) (Prod.ext ?_ ?_)
  · exact congrArg (fun f : Δ[1] ⟶ Δ[0] => f.app _ _) (stdSimplex.isTerminalObj₀.hom_ext
      (stdSimplex.isTerminalObj₀.from _) (stdSimplex.map (SimplexCategory.σ 0)))
  · change stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) = stdSimplex.objMk₁ 1
    ext i
    fin_cases i <;> rfl

/-- A constant map gives the identity edge. -/
theorem edgeOfMap_fst (k : Δ[0] ⟶ X) :
    edgeOfMap (fst Δ[0] Δ[1] ≫ k) = (Edge.id (yonedaEquiv k)).edge := by
  rw [edgeOfMap, lift_fst_assoc]
  exact (congrArg (fun f => yonedaEquiv (f ≫ k)) (stdSimplex.isTerminalObj₀.hom_ext _
    (stdSimplex.σ 0))).trans (stdSimplex.yonedaEquiv_σ_comp k 0)

variable {t : C ⊗ C ⟶ C} {u : C _⦋0⦌} {α : Homotopy ((α_ C C C).inv ≫ t ▷ C ≫ t) (C ◁ t ≫ t)}
  {r : Homotopy (lift (𝟙 C) (const u) ≫ t) (𝟙 C)} {a : C ⊗ M ⟶ M}
  {β : Homotopy ((α_ C C M).inv ≫ t ▷ M ≫ a) (C ◁ a ≫ a)}
  {l : Homotopy (lift (const u) (𝟙 M) ≫ a) (𝟙 M)}

/-- The class of `t (e, f)`, for the edges `e` and `f` given by two maps. -/
theorem exists_mapClass_eq (t : X ⊗ Y ⟶ M) {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌} (e : Edge x x')
    (f : Edge y y') {h : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X} {k : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Y}
    (he : edgeOfMap h = e.edge) (hf : edgeOfMap k = f.edge) :
    ∃ g : Edge (t.app (op ⦋0⦌) (x, y)) (t.app (op ⦋0⦌) (x', y')),
      edgeOfMap (lift h k ≫ t) = g.edge ∧ mapClass t e f = edgeClass g :=
  ⟨.ofTruncated ((e.toTruncated.tensor f.toTruncated).map ((truncation 2).map t)),
    congrArg (t.app (op ⦋1⦌)) (Prod.ext he hf), rfl⟩

/-- The laws for families of objects give Mac Lane's rules in the homotopy category. -/
instance isCoherent_of_actionLaws [h : ActionLaws α r β l] : IsCoherent α r β l where
  pentagon w x y m := by
    obtain ⟨w, rfl⟩ := yonedaEquiv.surjective w
    obtain ⟨x, rfl⟩ := yonedaEquiv.surjective x
    obtain ⟨y, rfl⟩ := yonedaEquiv.surjective y
    obtain ⟨m, rfl⟩ := yonedaEquiv.surjective m
    obtain ⟨p, q, s, hp₂, hp₀, hq₂, hq₀, hs₂, hs₀, hs₁⟩ := h.pentagon w x y m
    obtain ⟨e, he, he'⟩ := exists_mapClass_eq a (α.component (yonedaEquiv (lift w (lift x y))))
      (.id (yonedaEquiv m)) (edgeOfMap_component α _) (edgeOfMap_fst m)
    obtain ⟨f, hf, hf'⟩ := exists_mapClass_eq a (.id (yonedaEquiv w))
      (β.component (yonedaEquiv (lift x (lift y m)))) (edgeOfMap_fst w) (edgeOfMap_component β _)
    obtain ⟨g, hg, hg'⟩ := exists_edgeClass_comp e
      (β.component (yonedaEquiv (lift w (lift (lift x y ≫ t) m)))) p ((congrArg _ hp₂).trans he)
      ((congrArg _ hp₀).trans (edgeOfMap_component β _))
    obtain ⟨g₁, hg₁, hg₁'⟩ := exists_edgeClass_comp g f q ((congrArg _ hq₂).trans hg.symm)
      ((congrArg _ hq₀).trans hf)
    obtain ⟨g₂, hg₂, hg₂'⟩ := exists_edgeClass_comp
      (β.component (yonedaEquiv (lift (lift w x ≫ t) (lift y m))))
      (β.component (yonedaEquiv (lift w (lift x (lift y m ≫ a))))) s
      ((congrArg _ hs₂).trans (edgeOfMap_component β _))
      ((congrArg _ hs₀).trans (edgeOfMap_component β _))
    have hg₁₂ : g₁ = g₂ := Edge.ext (hg₁.trans ((congrArg _ hs₁).symm.trans hg₂.symm))
    refine Eq.trans ?_ (hg₁'.trans (hg₁₂ ▸ hg₂'.symm))
    exact (congrArg₂ (· ≫ _ ≫ ·) he' hf').trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ edgeClass f) hg'))
  triangle x m := by
    obtain ⟨x, rfl⟩ := yonedaEquiv.surjective x
    obtain ⟨m, rfl⟩ := yonedaEquiv.surjective m
    obtain ⟨p, hp₂, hp₀, hp₁⟩ := h.triangle x m
    obtain ⟨e, he, he'⟩ := exists_mapClass_eq a (.id (yonedaEquiv x)) (l.component (yonedaEquiv m))
      (edgeOfMap_fst x) (edgeOfMap_component l m)
    obtain ⟨f, hf, hf'⟩ := exists_mapClass_eq a (r.component (yonedaEquiv x)) (.id (yonedaEquiv m))
      (edgeOfMap_component r x) (edgeOfMap_fst m)
    obtain ⟨g, hg, hg'⟩ := exists_edgeClass_comp
      (β.component (yonedaEquiv (lift x (lift (const u) m)))) e p
      ((congrArg _ hp₂).trans (edgeOfMap_component β _)) ((congrArg _ hp₀).trans he)
    have hfg : g = f := Edge.ext (hg.trans ((congrArg _ hp₁).trans hf))
    exact (congrArg (_ ≫ ·) he').trans (hg'.trans (hfg ▸ hf'.symm))

end HomotopyCategory

end ComplementaryLemmas
