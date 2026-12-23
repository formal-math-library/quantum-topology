import Canon.Lemmas.ComplementaryLemmas.Cosmos.Pullbacks

/-!
# Pushouts in the 2-category of categories

For a category, as an object of the 2-category of categories, a colimit of a span in the sense of
∞-cosmology is a pushout, whatever the objects of arrows and of spans are.

## Main results

* `ComplementaryLemmas.CategoryComma.isPushoutOfDiagram_iff`
-/

universe v u

open CategoryTheory Bicategory Limits

namespace ComplementaryLemmas.CategoryComma

/-- A square commutes exactly if it does so with identities added. -/
theorem comp_id_square {C : Type*} [Category* C] {w x y y' z z' : C} {k : w ⟶ x} {l : x ⟶ y}
    {m : y ⟶ z} {l' : w ⟶ y'} {m' : y' ⟶ z'} {n : z' ⟶ z} :
    k ≫ l ≫ m ≫ 𝟙 _ = (l' ≫ m' ≫ 𝟙 _) ≫ n ↔ k ≫ l ≫ m = (l' ≫ m') ≫ n := by
  simp

/-- Maps to a constant span are the pairs of maps that agree on the middle. -/
theorem existsUnique_to_constant {a arr spn : Type*} [Category* a] [Category* arr] [Category* spn]
    {dom cod : arr ⥤ a} (κ : dom ⟶ cod) {l r : spn ⥤ arr} (φ : l ⋙ dom ⟶ r ⋙ cod)
    (hκ : ∀ {x y : arr} (m₀ : dom.obj x ⟶ dom.obj y) (m₁ : cod.obj x ⟶ cod.obj y),
      m₀ ≫ κ.app y = κ.app x ≫ m₁ → ∃! m : x ⟶ y, dom.map m = m₀ ∧ cod.map m = m₁)
    (hφ : ∀ {x y : spn} (m : l.obj x ⟶ l.obj y) (n : cod.obj (r.obj x) ⟶ cod.obj (r.obj y)),
      dom.map m ≫ φ.app y = φ.app x ≫ n → ∃! o : x ⟶ y, l.map o = m ∧ cod.map (r.map o) = n)
    {N : a} {D C : spn} (j₁ : cod.obj (l.obj D) ≅ N) (j₂ : cod.obj (r.obj D) ≅ N)
    [IsIso (κ.app (l.obj D))] (hj : κ.app (l.obj D) ≫ j₁.hom = φ.app D ≫ j₂.hom)
    (u₁ : cod.obj (l.obj C) ⟶ N) (u₂ : cod.obj (r.obj C) ⟶ N)
    (hu : κ.app (l.obj C) ≫ u₁ = φ.app C ≫ u₂) :
    ∃! θ : C ⟶ D, cod.map (l.map θ) ≫ j₁.hom = u₁ ∧ cod.map (r.map θ) ≫ j₂.hom = u₂ := by
  obtain ⟨m, ⟨hm₀, hm₁⟩, hm⟩ := hκ (κ.app (l.obj C) ≫ (u₁ ≫ j₁.inv) ≫ inv (κ.app (l.obj D)))
    (u₁ ≫ j₁.inv) (by simp)
  obtain ⟨θ, ⟨hθ₁, hθ₂⟩, hθ⟩ := hφ m (u₂ ≫ j₂.inv) (by
    rw [hm₀, ← cancel_mono j₂.hom, Category.assoc, Category.assoc, ← hj]
    simp [hu])
  refine ⟨θ, ⟨by rw [hθ₁, hm₁, Category.assoc, Iso.inv_hom_id, Category.comp_id],
    by rw [hθ₂, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩,
    fun θ' ⟨h₁, h₂⟩ => hθ θ' ⟨hm _ ⟨?_, by
      rw [← h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩, by
      rw [← h₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩⟩
  rw [← Category.assoc, IsIso.eq_comp_inv, ← h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact κ.naturality (l.map θ')

variable {a arr e : Cat.{v, max u v}} {dom cod : arr ⟶ a} {κ : dom ⟶ cod} {l r : e ⟶ arr}
  {δ : a ⟶ e}

/-- The second arm of a span, as an arrow from the domain of the first. -/
abbrev spanMiddle (κ : dom ⟶ cod) (h : l ≫ dom = r ≫ dom) : l ≫ dom ⟶ r ≫ cod :=
  eqToHom h ≫ r ◁ κ

/-- Maps of spans are commuting diagrams. -/
theorem existsUnique_span (h : IsSpanObject κ l r) {x y : e}
    (m : l.toFunctor.obj x ⟶ l.toFunctor.obj y)
    (n : (r ≫ cod).toFunctor.obj x ⟶ (r ≫ cod).toFunctor.obj y)
    (w : dom.toFunctor.map m ≫ (spanMiddle κ h.comp_dom).toNatTrans.app y =
      (spanMiddle κ h.comp_dom).toNatTrans.app x ≫ n) :
    ∃! o : x ⟶ y, l.toFunctor.map o = m ∧ (r ≫ cod).toFunctor.map o = n :=
  existsUnique_of_isWeakCommaSquare h.isWeakCommaSquare m n (comp_id_square.2 w)

theorem _root_.ComplementaryLemmas.IsConstantPair.left_cod (h : IsConstantPair κ l r δ) :
    (δ ≫ l) ≫ cod = 𝟙 a := by
  obtain ⟨i, -, h₁, -, hl, -⟩ := h
  rw [hl, h₁]

theorem _root_.ComplementaryLemmas.IsConstantPair.right_cod (h : IsConstantPair κ l r δ) :
    (δ ≫ r) ≫ cod = 𝟙 a := by
  obtain ⟨i, -, h₁, -, -, hr⟩ := h
  rw [hr, h₁]

section Legs

variable {X : Cat.{v, max u v}} {c : X ⟶ e} (t : LeftLift δ c) (hδ : IsConstantPair κ l r δ) (x : X)

/-- The first leg of a colimit cocone of a span. -/
def fstColeg : cod.toFunctor.obj (l.toFunctor.obj (c.toFunctor.obj x)) ⟶ t.lift.toFunctor.obj x :=
  cod.toFunctor.map (l.toFunctor.map (t.unit.toNatTrans.app x)) ≫
    (eqToHom hδ.left_cod).toNatTrans.app _

/-- The second leg of a colimit cocone of a span. -/
def sndColeg : cod.toFunctor.obj (r.toFunctor.obj (c.toFunctor.obj x)) ⟶ t.lift.toFunctor.obj x :=
  cod.toFunctor.map (r.toFunctor.map (t.unit.toNatTrans.app x)) ≫
    (eqToHom hδ.right_cod).toNatTrans.app _

end Legs

/-- **Colimits of spans are pushouts.** -/
theorem isPushoutOfDiagram_iff {X : Cat.{v, max u v}} {c : X ⟶ e} (t : LeftLift δ c)
    (h : IsSpanObject κ l r) (hδ : IsConstantPair κ l r δ) :
    IsPushoutOfDiagram κ l r δ t ↔ ∀ x : X, IsPushout
      (κ.toNatTrans.app (l.toFunctor.obj (c.toFunctor.obj x)))
      ((spanMiddle κ h.comp_dom).toNatTrans.app (c.toFunctor.obj x))
      (fstColeg t hδ x) (sndColeg t hδ x) := by
  obtain ⟨i, h₀, h₁, hi, hl, hr⟩ := id hδ
  have hl' := app_eq_eqToHom h₀ h₁ hi hl
  have hr' := app_eq_eqToHom h₀ h₁ hi hr
  let j₁ : (δ ≫ l) ≫ cod ≅ 𝟙 a := eqToIso hδ.left_cod
  let j₂ : (δ ≫ r) ≫ cod ≅ 𝟙 a := eqToIso hδ.right_cod
  have hK (N : a) : IsIso (κ.toNatTrans.app (l.toFunctor.obj (δ.toFunctor.obj N))) := by
    rw [show κ.toNatTrans.app (l.toFunctor.obj (δ.toFunctor.obj N)) = _ from hl' N]
    infer_instance
  have hm (N : a) : κ.toNatTrans.app (l.toFunctor.obj (δ.toFunctor.obj N)) ≫
      j₁.hom.toNatTrans.app N =
        (spanMiddle κ h.comp_dom).toNatTrans.app (δ.toFunctor.obj N) ≫ j₂.hom.toNatTrans.app N :=
    eqToHom_comp_eq ⟨_, hl' N⟩ ⟨_, Cat.eqToHom_app _ _ hδ.left_cod N⟩
      ⟨_, (congrArg₂ (· ≫ ·) (Cat.eqToHom_app (l ≫ dom) (r ≫ dom) h.comp_dom
        (δ.toFunctor.obj N)) (hr' N)).trans (eqToHom_trans _ _)⟩
      ⟨_, Cat.eqToHom_app _ _ hδ.right_cod N⟩
  refine (and_iff_right h).trans ((and_iff_right hδ).trans ((leftLift_isAbsKan_iff t).trans
    (forall_comm.trans (forall_congr' fun x => ?_))))
  let L := t.lift.toFunctor.obj x
  let C := c.toFunctor.obj x
  let η : C ⟶ δ.toFunctor.obj L := t.unit.toNatTrans.app x
  have n₁ {N : a} (s : L ⟶ N) : fstColeg t hδ x ≫ s =
      cod.toFunctor.map (l.toFunctor.map (η ≫ δ.toFunctor.map s)) ≫ j₁.hom.toNatTrans.app N := by
    have : cod.toFunctor.map (l.toFunctor.map (δ.toFunctor.map s)) ≫ j₁.hom.toNatTrans.app N =
        j₁.hom.toNatTrans.app L ≫ s := j₁.hom.toNatTrans.naturality s
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) this.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((l ≫ cod).toFunctor.map_comp η (δ.toFunctor.map s)).symm)
  have n₂ {N : a} (s : L ⟶ N) : sndColeg t hδ x ≫ s =
      cod.toFunctor.map (r.toFunctor.map (η ≫ δ.toFunctor.map s)) ≫ j₂.hom.toNatTrans.app N := by
    have : cod.toFunctor.map (r.toFunctor.map (δ.toFunctor.map s)) ≫ j₂.hom.toNatTrans.app N =
        j₂.hom.toNatTrans.app L ≫ s := j₂.hom.toNatTrans.naturality s
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) this.symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((r ≫ cod).toFunctor.map_comp η (δ.toFunctor.map s)).symm)
  have hu {N : a} (u₁ : cod.toFunctor.obj (l.toFunctor.obj C) ⟶ N)
      (u₂ : cod.toFunctor.obj (r.toFunctor.obj C) ⟶ N)
      (hu : κ.toNatTrans.app (l.toFunctor.obj C) ≫ u₁ =
        (spanMiddle κ h.comp_dom).toNatTrans.app C ≫ u₂) :=
    existsUnique_to_constant κ.toNatTrans (spanMiddle κ h.comp_dom).toNatTrans
      (existsUnique_arrow h.isGenericArrow) (existsUnique_span h) (D := δ.toFunctor.obj N)
      ((Cat.Hom.toNatIso j₁).app N) ((Cat.Hom.toNatIso j₂).app N) (hm N) u₁ u₂ hu
  have w {N : a} (θ : C ⟶ δ.toFunctor.obj N) :
      κ.toNatTrans.app (l.toFunctor.obj C) ≫
        cod.toFunctor.map (l.toFunctor.map θ) ≫ j₁.hom.toNatTrans.app N =
      (spanMiddle κ h.comp_dom).toNatTrans.app C ≫
        cod.toFunctor.map (r.toFunctor.map θ) ≫ j₂.hom.toNatTrans.app N := by
    have w₁ : dom.toFunctor.map (l.toFunctor.map θ) ≫
        κ.toNatTrans.app (l.toFunctor.obj (δ.toFunctor.obj N)) =
          κ.toNatTrans.app (l.toFunctor.obj C) ≫ cod.toFunctor.map (l.toFunctor.map θ) :=
      κ.toNatTrans.naturality (l.toFunctor.map θ)
    have w₂ : dom.toFunctor.map (l.toFunctor.map θ) ≫
        (spanMiddle κ h.comp_dom).toNatTrans.app (δ.toFunctor.obj N) =
          (spanMiddle κ h.comp_dom).toNatTrans.app C ≫ cod.toFunctor.map (r.toFunctor.map θ) :=
      (spanMiddle κ h.comp_dom).toNatTrans.naturality θ
    refine ((reassoc_of% w₁) _).symm.trans ((congrArg (_ ≫ ·) (hm N)).trans ?_)
    exact (reassoc_of% w₂) _
  refine ⟨fun H => ⟨⟨w η⟩, ⟨?_⟩⟩, fun H N => ⟨fun s s' hs => ?_, fun θ => ?_⟩⟩
  · have key {N : a} (u₁ : cod.toFunctor.obj (l.toFunctor.obj C) ⟶ N)
        (u₂ : cod.toFunctor.obj (r.toFunctor.obj C) ⟶ N)
        (h' : κ.toNatTrans.app (l.toFunctor.obj C) ≫ u₁ =
          (spanMiddle κ h.comp_dom).toNatTrans.app C ≫ u₂) :
        ∃! s : L ⟶ N, fstColeg t hδ x ≫ s = u₁ ∧ sndColeg t hδ x ≫ s = u₂ := by
      obtain ⟨θ, ⟨h₁, h₂⟩, hθ⟩ := hu u₁ u₂ h'
      obtain ⟨s, hs : η ≫ δ.toFunctor.map s = θ⟩ := (H N).2 θ
      exact ⟨s, ⟨(n₁ s).trans (hs ▸ h₁), (n₂ s).trans (hs ▸ h₂)⟩, fun s' hs' => (H N).1
        ((hθ _ ⟨(n₁ s').symm.trans hs'.1, (n₂ s').symm.trans hs'.2⟩).trans hs.symm)⟩
    exact PushoutCocone.IsColimit.mk _ (fun s => (key s.inl s.inr s.condition).choose)
      (fun s => (key s.inl s.inr s.condition).choose_spec.1.1)
      (fun s => (key s.inl s.inr s.condition).choose_spec.1.2)
      fun s m h₁ h₂ => (key s.inl s.inr s.condition).choose_spec.2 m ⟨h₁, h₂⟩
  · have hs' : η ≫ δ.toFunctor.map s = η ≫ δ.toFunctor.map s' := hs
    exact H.hom_ext (by rw [n₁, n₁, hs']) (by rw [n₂, n₂, hs'])
  · obtain ⟨_, -, hθ⟩ := hu _ _ (w θ)
    refine ⟨H.desc _ _ (w θ), (hθ _ ⟨?_, ?_⟩).trans (hθ θ ⟨rfl, rfl⟩).symm⟩
    · exact (n₁ _).symm.trans (H.inl_desc _ _ _)
    · exact (n₂ _).symm.trans (H.inr_desc _ _ _)

end ComplementaryLemmas.CategoryComma
