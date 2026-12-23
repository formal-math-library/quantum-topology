import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.Gluing
import Canon.Lemmas.InfinityCat.PullbackCoproductInitial

/-!
# Coproducts with a fixed object take fibre products to pushouts

Let `X₁`, `X₂`, their fibre product `X` and `Z` be corepresented left fibrations over `Y`, and
let objects `b₁`, `b₂`, `b` of `Y` be coproducts, in the homotopy category, of the corepresenting
object of `Z` with those of `X₁`, `X₂`, `X`.  These coproducts corepresent the base changes to
`Z`, whose fibre product over `Z` is the base change of `X`.  So a left adjoint to the nerve of a
category takes the square from the object of `Z` to `b` through `b₁` and `b₂` to a pushout.

## Main results

* `InfinityCat.exists_isStronglyInitial_of_coproduct`: a coproduct corepresents the fibre product.
* `InfinityCat.Adjunction.isPushout_of_coproducts`: the pushout.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits
open SSet (edgeClass)
open InfinityCat.NerveEdge (obj hom hom_comp hom_congr)

noncomputable section

namespace InfinityCat

/-- Edges with composites of classes in a triangle. -/
private theorem class_comp_of_compStruct {Y : SSet.{u}} [Quasicategory Y] {a b c : Y _⦋0⦌}
    {e : Edge a b} {e' : Edge b c} {f : Edge a c} (t : Edge.CompStruct e e' f) :
    edgeClass e ≫ edgeClass e' = edgeClass f :=
  (TwoCells.nonempty_compStruct_iff e e' f).1 ⟨t⟩

/-- **A coproduct corepresents the fibre product.**  If the fibre product of two corepresented
left fibrations is corepresented and `b` is a coproduct of the two objects, it is corepresented
by a vertex over `b` with projections over the two legs. -/
theorem exists_isStronglyInitial_of_coproduct {Y Z X : SSet.{u}} [Quasicategory Y]
    [Quasicategory Z] [Quasicategory X] {g : Z ⟶ Y} (hg : leftFibrations g) {r : X ⟶ Y}
    (hr : leftFibrations r) {z : Z _⦋0⦌} (hz : IsStronglyInitial z) {x : X _⦋0⦌}
    (hx : IsStronglyInitial x) (hex : ∃ w : (pullback g r : SSet.{u}) _⦋0⦌, IsStronglyInitial w)
    {b : Y _⦋0⦌} (e : Edge (g.app _ z) b) (δ : Edge (r.app _ x) b)
    (hcop : ∀ (y : Y _⦋0⦌) (p : hoObj (g.app _ z) ⟶ hoObj y)
      (p' : hoObj (r.app _ x) ⟶ hoObj y),
      ∃! t : hoObj b ⟶ hoObj y, edgeClass e ≫ t = p ∧ edgeClass δ ≫ t = p') :
    ∃ (w : (pullback g r : SSet.{u}) _⦋0⦌) (_ : IsStronglyInitial w)
      (k : Edge z ((pullback.fst g r).app _ w)) (k' : Edge x ((pullback.snd g r).app _ w)),
      g.app _ ((pullback.fst g r).app _ w) = b ∧ g.app _ k.edge = e.edge ∧
        r.app _ k'.edge = δ.edge := by
  obtain ⟨y, a, hy, ha⟩ := hg.exists_edge_lift z e
  obtain ⟨y', a', hy', ha'⟩ := hr.exists_edge_lift x δ
  subst hy
  obtain ⟨w, hw₁, hw₂⟩ := exists_pullback_app y y' hy'.symm
  subst hw₁ hw₂
  refine ⟨w, ?_, a, a', rfl, ha, ha'⟩
  refine isStronglyInitial_pullback_of_existsUnique hg hr hz hx hex (edgeClass a) (edgeClass a')
    fun v p p' => ?_
  obtain rfl : a.map g = e := Edge.ext ha
  obtain rfl : (a'.map r).ofEq rfl hy' = δ := Edge.ext ha'
  refine (existsUnique_congr fun t => and_congr Iff.rfl (iff_of_eq ?_)).1 (hcop v p p')
  exact congrArg (fun c => c ≫ t = p') (edgeClass_ofEq_tgt (a'.map r) hy')

namespace Adjunction

variable {C : Type (u + 1)} [Category.{u} C] {A : SSet.{u + 1}} {hA : SSet.Quasicategory A}
  {hN : SSet.Quasicategory (nerve C : SSet.{u + 1})}
  {F : A ⟶ nerve C} {G : (nerve C : SSet.{u + 1}) ⟶ A}
  (adj : Adjunction (C := ⟨A, hA⟩) (D := ⟨nerve C, hN⟩) (InducedCategory.homMk F)
    (InducedCategory.homMk G))

omit hA hN in
/-- Edges with one class have one map. -/
theorem hom_eq_of_edgeClass_eq {Y : SSet.{u + 1}} [Quasicategory Y] (φ : Y ⟶ nerve C)
    {a b : Y _⦋0⦌} {e e' : Edge a b} (h : edgeClass e = edgeClass e') :
    hom (e.map φ) = hom (e'.map φ) := by
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id b) e').2
    (((congrArg (edgeClass e ≫ ·) (Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj Y) b)).trans
      (Category.comp_id _)).trans h)
  have h' := hom_comp (t.map φ)
  rw [Edge.map_id, NerveEdge.hom_id, Category.comp_id] at h'
  exact h'

include adj in
/-- **Coproducts with a fixed object take fibre products to pushouts.** -/
theorem isPushout_of_coproducts {Y Z X X₁ X₂ : SSet.{u + 1}} [Quasicategory Y] {q : Y ⟶ A}
    (hq : leftFibrations q) {g : Z ⟶ Y} (hg : leftFibrations g) {z : Z _⦋0⦌}
    (hz : IsStronglyInitial z) {p₁ : X ⟶ X₁} {p₂ : X ⟶ X₂} {r₁ : X₁ ⟶ Y} {r₂ : X₂ ⟶ Y}
    (sq : IsPullback p₁ p₂ r₁ r₂) (hr₁ : leftFibrations r₁) (hr₂ : leftFibrations r₂)
    {x : X _⦋0⦌} (hx : IsStronglyInitial x) {x₁ : X₁ _⦋0⦌} (hx₁ : IsStronglyInitial x₁)
    {x₂ : X₂ _⦋0⦌} (hx₂ : IsStronglyInitial x₂)
    (hex : ∃ w : (pullback g (p₁ ≫ r₁) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w)
    (hex₁ : ∃ w : (pullback g r₁ : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w)
    (hex₂ : ∃ w : (pullback g r₂ : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w)
    (m₁ : Edge x₁ (p₁.app _ x)) (m₂ : Edge x₂ (p₂.app _ x))
    {b b₁ b₂ : Y _⦋0⦌} (e : Edge (g.app _ z) b) (e₁ : Edge (g.app _ z) b₁)
    (e₂ : Edge (g.app _ z) b₂) (δ : Edge ((p₁ ≫ r₁).app _ x) b) (δ₁ : Edge (r₁.app _ x₁) b₁)
    (δ₂ : Edge (r₂.app _ x₂) b₂) (d₁ : Edge b₁ b) (d₂ : Edge b₂ b)
    (he₁ : edgeClass e₁ ≫ edgeClass d₁ = edgeClass e)
    (he₂ : edgeClass e₂ ≫ edgeClass d₂ = edgeClass e)
    (hδ₁ : edgeClass δ₁ ≫ edgeClass d₁ = edgeClass (m₁.map r₁) ≫ edgeClass δ)
    (hδ₂ : edgeClass δ₂ ≫ edgeClass d₂ = edgeClass ((m₂.map r₂).ofEq rfl
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) x).symm) ≫ edgeClass δ)
    (hcop : ∀ (y : Y _⦋0⦌) (p : hoObj (g.app _ z) ⟶ hoObj y)
      (p' : hoObj ((p₁ ≫ r₁).app _ x) ⟶ hoObj y),
      ∃! t : hoObj b ⟶ hoObj y, edgeClass e ≫ t = p ∧ edgeClass δ ≫ t = p')
    (hcop₁ : ∀ (y : Y _⦋0⦌) (p : hoObj (g.app _ z) ⟶ hoObj y)
      (p' : hoObj (r₁.app _ x₁) ⟶ hoObj y),
      ∃! t : hoObj b₁ ⟶ hoObj y, edgeClass e₁ ≫ t = p ∧ edgeClass δ₁ ≫ t = p')
    (hcop₂ : ∀ (y : Y _⦋0⦌) (p : hoObj (g.app _ z) ⟶ hoObj y)
      (p' : hoObj (r₂.app _ x₂) ⟶ hoObj y),
      ∃! t : hoObj b₂ ⟶ hoObj y, edgeClass e₂ ≫ t = p ∧ edgeClass δ₂ ≫ t = p') :
    IsPushout (hom (e₁.map (q ≫ F))) (hom (e₂.map (q ≫ F))) (hom (d₁.map (q ≫ F)))
      (hom (d₂.map (q ≫ F))) := by
  let r := p₁ ≫ r₁
  have hp₁ : leftFibrations p₁ :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq.flip hr₂
  have hr : leftFibrations r :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hp₁ hr₁
  have := hg.innerFibration
  have := hr.innerFibration
  have := hr₁.innerFibration
  have := hr₂.innerFibration
  have : Quasicategory Z := quasicategory_of_innerFibration g
  have : Quasicategory X := quasicategory_of_innerFibration r
  have : Quasicategory X₁ := quasicategory_of_innerFibration r₁
  have : Quasicategory X₂ := quasicategory_of_innerFibration r₂
  obtain ⟨w, hw, k, k', hwb, hk, hk'⟩ :=
    exists_isStronglyInitial_of_coproduct hg hr hz hx hex e δ hcop
  obtain ⟨w₁, hw₁, k₁, k₁', hwb₁, hk₁, hk₁'⟩ :=
    exists_isStronglyInitial_of_coproduct hg hr₁ hz hx₁ hex₁ e₁ δ₁ hcop₁
  obtain ⟨w₂, hw₂, k₂, k₂', hwb₂, hk₂, hk₂'⟩ :=
    exists_isStronglyInitial_of_coproduct hg hr₂ hz hx₂ hex₂ e₂ δ₂ hcop₂
  -- the base changes to `Z` form a fibre product
  let π₁ : pullback g r ⟶ pullback g r₁ := pullback.lift (pullback.fst g r)
    (pullback.snd g r ≫ p₁) (pullback.condition.trans (Category.assoc _ _ _).symm)
  let π₂ : pullback g r ⟶ pullback g r₂ := pullback.lift (pullback.fst g r)
    (pullback.snd g r ≫ p₂) (pullback.condition.trans
      ((congrArg (pullback.snd g r ≫ ·) sq.w).trans (Category.assoc _ _ _).symm))
  have hπ₁ : π₁ ≫ pullback.fst g r₁ = pullback.fst g r := pullback.lift_fst _ _ _
  have hπ₁' : π₁ ≫ pullback.snd g r₁ = pullback.snd g r ≫ p₁ := pullback.lift_snd _ _ _
  have hπ₂ : π₂ ≫ pullback.fst g r₂ = pullback.fst g r := pullback.lift_fst _ _ _
  have hπ₂' : π₂ ≫ pullback.snd g r₂ = pullback.snd g r ≫ p₂ := pullback.lift_snd _ _ _
  have sq' : IsPullback π₁ π₂ (pullback.fst g r₁) (pullback.fst g r₂) := by
    refine IsPullback.mk' (hπ₁.trans hπ₂.symm) (fun T f f' h₁ h₂ => ?_) fun T a a' ha => ?_
    · refine pullback.hom_ext ?_ (sq.hom_ext ?_ ?_)
      · rw [← hπ₁, ← Category.assoc, h₁, Category.assoc]
      · rw [Category.assoc, Category.assoc, ← hπ₁', ← Category.assoc, h₁, Category.assoc]
      · rw [Category.assoc, Category.assoc, ← hπ₂', ← Category.assoc, h₂, Category.assoc]
    · have hcond : (a ≫ pullback.snd g r₁) ≫ r₁ = (a' ≫ pullback.snd g r₂) ≫ r₂ := by
        rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
          reassoc_of% ha]
      refine ⟨pullback.lift (a ≫ pullback.fst g r₁)
        (sq.lift (a ≫ pullback.snd g r₁) (a' ≫ pullback.snd g r₂) hcond)
        (by rw [Category.assoc, pullback.condition, ← Category.assoc, sq.lift_fst_assoc]),
        pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, hπ₁, pullback.lift_fst]
      · rw [Category.assoc, hπ₁', pullback.lift_snd_assoc, sq.lift_fst]
      · rw [Category.assoc, hπ₂, pullback.lift_fst, ha]
      · rw [Category.assoc, hπ₂', pullback.lift_snd_assoc, sq.lift_snd]
  have hf₁ : leftFibrations (pullback.fst g r₁) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) g r₁ hr₁
  have hf₂ : leftFibrations (pullback.fst g r₂) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) g r₂ hr₂
  have hf : leftFibrations (pullback.fst g r) :=
    MorphismProperty.pullback_fst (P := leftHornInclusions.rlp) g r hr
  have hgq : leftFibrations (g ≫ q) := MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hg hq
  have hf₀ : leftFibrations (π₁ ≫ pullback.fst g r₁ ≫ g ≫ q) := by
    rw [← Category.assoc, hπ₁]
    exact MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hf hgq
  obtain ⟨n₁⟩ := hw₁.nonempty_edge (π₁.app _ w)
  obtain ⟨n₂⟩ := hw₂.nonempty_edge (π₂.app _ w)
  have key := adj.isPushout_of_isPullback sq' (g ≫ q) hf₁ hgq
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hf₂ hgq) hf₀ hw hw₁ hw₂ hz k₁ k₂ n₁ n₂
  -- the edges between the coproducts
  have hb₁ : g.app _ ((pullback.fst g r₁).app _ (π₁.app _ w)) = b :=
    (congrArg (g.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app hπ₁ (op ⦋0⦌)) w)).trans hwb
  have hb₂ : g.app _ ((pullback.fst g r₂).app _ (π₂.app _ w)) = b :=
    (congrArg (g.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app hπ₂ (op ⦋0⦌)) w)).trans hwb
  let M₁ : Edge b₁ b := ((n₁.map (pullback.fst g r₁)).map g).ofEq hwb₁ hb₁
  let M₂ : Edge b₂ b := ((n₂.map (pullback.fst g r₂)).map g).ofEq hwb₂ hb₂
  have hM₁ : edgeClass M₁ = edgeClass d₁ := by
    refine (hcop₁ b (edgeClass e) (edgeClass (m₁.map r₁) ≫ edgeClass δ)).unique ⟨?_, ?_⟩ ⟨he₁, hδ₁⟩
    · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hπ₁ (op ⦋0⦌)) w
      obtain ⟨t⟩ := hz.nonempty_compStruct k₁ (n₁.map (pullback.fst g r₁)) (k.ofEq rfl hv.symm)
      exact class_comp_of_compStruct ((t.map g).ofEq hk₁ rfl hk)
    · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hπ₁' (op ⦋0⦌)) w
      obtain ⟨c⟩ := hx₁.nonempty_edge ((pullback.snd g r₁).app _ (π₁.app _ w))
      obtain ⟨t⟩ := hx₁.nonempty_compStruct k₁' (n₁.map (pullback.snd g r₁)) c
      obtain ⟨t'⟩ := hx₁.nonempty_compStruct m₁ ((k'.map p₁).ofEq rfl hv.symm) c
      let c' : Edge (r₁.app _ x₁) b :=
        (c.map r₁).ofEq rfl ((app_fst_pullback g r₁ (π₁.app _ w)).symm.trans hb₁)
      exact (class_comp_of_compStruct (e := δ₁) (e' := M₁) (f := c')
        ((t.map r₁).ofEq hk₁' (app_fst_pullback g r₁ n₁.edge).symm rfl)).trans
        (class_comp_of_compStruct (e := m₁.map r₁) (e' := δ) (f := c')
          ((t'.map r₁).ofEq rfl hk' rfl)).symm
  have hM₂ : edgeClass M₂ = edgeClass d₂ := by
    refine (hcop₂ b (edgeClass e) (edgeClass ((m₂.map r₂).ofEq rfl
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋0⦌)) x).symm) ≫
        edgeClass δ)).unique ⟨?_, ?_⟩ ⟨he₂, hδ₂⟩
    · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hπ₂ (op ⦋0⦌)) w
      obtain ⟨t⟩ := hz.nonempty_compStruct k₂ (n₂.map (pullback.fst g r₂)) (k.ofEq rfl hv.symm)
      exact class_comp_of_compStruct ((t.map g).ofEq hk₂ rfl hk)
    · have hv := ConcreteCategory.congr_hom (NatTrans.congr_app hπ₂' (op ⦋0⦌)) w
      obtain ⟨c⟩ := hx₂.nonempty_edge ((pullback.snd g r₂).app _ (π₂.app _ w))
      obtain ⟨t⟩ := hx₂.nonempty_compStruct k₂' (n₂.map (pullback.snd g r₂)) c
      obtain ⟨t'⟩ := hx₂.nonempty_compStruct m₂ ((k'.map p₂).ofEq rfl hv.symm) c
      let c' : Edge (r₂.app _ x₂) b :=
        (c.map r₂).ofEq rfl ((app_fst_pullback g r₂ (π₂.app _ w)).symm.trans hb₂)
      have hδ' : r₂.app _ (p₂.app _ k'.edge) = δ.edge :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋1⦌)) k'.edge).symm.trans hk'
      exact (class_comp_of_compStruct (e := δ₂) (e' := M₂) (f := c')
        ((t.map r₂).ofEq hk₂' (app_fst_pullback g r₂ n₂.edge).symm rfl)).trans
        (class_comp_of_compStruct (e := (m₂.map r₂).ofEq rfl _) (e' := δ) (f := c')
          ((t'.map r₂).ofEq rfl hδ' rfl)).symm
  -- compare the squares
  have conj : ∀ {A B A' B' : C} (f : A' ⟶ B') (p : A = A') (r : B' = B) (p' : A = A')
      (r' : B = B'), (eqToHom p ≫ f ≫ eqToHom r) ≫ eqToHom r' = eqToHom p' ≫ f := by
    intro A B A' B' f p r p' r'
    subst p r
    simp
  refine key.of_iso (Iso.refl _) (eqToIso (congrArg (fun y => obj (F.app _ (q.app _ y))) hwb₁))
    (eqToIso (congrArg (fun y => obj (F.app _ (q.app _ y))) hwb₂))
    (eqToIso (congrArg (fun y => obj (F.app _ (q.app _ y))) hb₁)) ?_ ?_ ?_ ?_
  · exact (congrArg (· ≫ _) (hom_congr ((k₁.map (g ≫ q)).map F) (e₁.map (q ≫ F)) rfl
      (congrArg (fun y => F.app _ (q.app _ y)) hwb₁)
      (congrArg (fun s => F.app _ (q.app _ s)) hk₁))).trans
        (conj _ _ _ rfl (congrArg (fun y => obj (F.app _ (q.app _ y))) hwb₁))
  · exact (congrArg (· ≫ _) (hom_congr ((k₂.map (g ≫ q)).map F) (e₂.map (q ≫ F)) rfl
      (congrArg (fun y => F.app _ (q.app _ y)) hwb₂)
      (congrArg (fun s => F.app _ (q.app _ s)) hk₂))).trans
        (conj _ _ _ rfl (congrArg (fun y => obj (F.app _ (q.app _ y))) hwb₂))
  · rw [← hom_eq_of_edgeClass_eq (q ≫ F) hM₁]
    exact (congrArg (· ≫ _) (hom_congr ((n₁.map (pullback.fst g r₁ ≫ g ≫ q)).map F)
      (M₁.map (q ≫ F)) (congrArg (fun y => F.app _ (q.app _ y)) hwb₁)
      (congrArg (fun y => F.app _ (q.app _ y)) hb₁) rfl)).trans
        (conj _ _ _ (congrArg (fun y => obj (F.app _ (q.app _ y))) hwb₁)
          (congrArg (fun y => obj (F.app _ (q.app _ y))) hb₁))
  · rw [← hom_eq_of_edgeClass_eq (q ≫ F) hM₂]
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _
      (congrArg (fun y => obj (F.app _ (q.app _ y))) hb₁)))).trans ?_
    exact (congrArg (· ≫ _) (hom_congr ((n₂.map (pullback.fst g r₂ ≫ g ≫ q)).map F)
      (M₂.map (q ≫ F)) (congrArg (fun y => F.app _ (q.app _ y)) hwb₂)
      (congrArg (fun y => F.app _ (q.app _ y)) hb₂) rfl)).trans
        (conj _ _ _ (congrArg (fun y => obj (F.app _ (q.app _ y))) hwb₂)
          (congrArg (fun y => obj (F.app _ (q.app _ y))) hb₂))

end Adjunction

end InfinityCat
