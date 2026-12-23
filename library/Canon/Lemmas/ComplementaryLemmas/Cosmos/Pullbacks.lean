import Canon.AlgebraicTopology.Quasicategory.Cosmos.Limits.Pullback
import Canon.Lemmas.ComplementaryLemmas.Cosmos.AbsoluteLifting
import Canon.Lemmas.ComplementaryLemmas.Cosmos.CommaCategory
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pullbacks in the 2-category of categories

For a category, as an object of the 2-category of categories, a limit of a cospan in the sense of
∞-cosmology is a pullback, whatever the objects of arrows and of cospans are.

## Main results

* `ComplementaryLemmas.CategoryComma.isPullbackOfDiagram_iff`
-/

universe v u

open CategoryTheory Bicategory Limits

namespace ComplementaryLemmas.CategoryComma

section Squares

variable {C : Type*} [Category* C] {w x y z : C} {k : w ⟶ x} {l : x ⟶ z} {m : w ⟶ y} {n : y ⟶ z}

/-- A square commutes exactly if it does so with identities added. -/
theorem comp_id_ids : k ≫ 𝟙 _ ≫ l ≫ 𝟙 _ = (𝟙 _ ≫ m ≫ 𝟙 _) ≫ n ↔ k ≫ l = m ≫ n := by
  simp

/-- A square commutes exactly if it does so with identities added. -/
theorem id_comp_square : k ≫ 𝟙 _ ≫ l = (𝟙 _ ≫ m) ≫ n ↔ k ≫ l = m ≫ n := by
  simp

/-- Two composites of equalities agree. -/
theorem eqToHom_comp_eq (hk : ∃ h, k = eqToHom h) (hl : ∃ h, l = eqToHom h)
    (hm : ∃ h, m = eqToHom h) (hn : ∃ h, n = eqToHom h) : k ≫ l = m ≫ n := by
  obtain ⟨rfl, rfl⟩ := hk
  obtain ⟨rfl, rfl⟩ := hl
  obtain ⟨rfl, rfl⟩ := hm
  obtain ⟨h, rfl⟩ := hn
  simp

end Squares

/-- Maps from a constant cospan are the pairs of maps that agree in the middle. -/
theorem existsUnique_of_constant {a arr csp : Type*} [Category* a] [Category* arr] [Category* csp]
    {dom cod : arr ⥤ a} (κ : dom ⟶ cod) {l r : csp ⥤ arr} (φ : r ⋙ dom ⟶ l ⋙ cod)
    (hκ : ∀ {x y : arr} (m₀ : dom.obj x ⟶ dom.obj y) (m₁ : cod.obj x ⟶ cod.obj y),
      m₀ ≫ κ.app y = κ.app x ≫ m₁ → ∃! m : x ⟶ y, dom.map m = m₀ ∧ cod.map m = m₁)
    (hφ : ∀ {x y : csp} (m : dom.obj (r.obj x) ⟶ dom.obj (r.obj y)) (n : l.obj x ⟶ l.obj y),
      m ≫ φ.app y = φ.app x ≫ cod.map n → ∃! o : x ⟶ y, dom.map (r.map o) = m ∧ l.map o = n)
    {N : a} {D C : csp} (i₁ : N ≅ dom.obj (l.obj D)) (i₂ : N ≅ dom.obj (r.obj D))
    [IsIso (κ.app (l.obj D))] (hi : i₁.hom ≫ κ.app (l.obj D) = i₂.hom ≫ φ.app D)
    (u₁ : N ⟶ dom.obj (l.obj C)) (u₂ : N ⟶ dom.obj (r.obj C))
    (hu : u₁ ≫ κ.app (l.obj C) = u₂ ≫ φ.app C) :
    ∃! θ : D ⟶ C, i₁.hom ≫ dom.map (l.map θ) = u₁ ∧ i₂.hom ≫ dom.map (r.map θ) = u₂ := by
  obtain ⟨n, ⟨hn₀, hn₁⟩, hn⟩ := hκ (i₁.inv ≫ u₁)
    (inv (κ.app (l.obj D)) ≫ (i₁.inv ≫ u₁) ≫ κ.app (l.obj C)) (by simp)
  obtain ⟨θ, ⟨hθ₁, hθ₂⟩, hθ⟩ := hφ (i₂.inv ≫ u₂) n (by
    rw [hn₁, Category.assoc, ← hu, ← cancel_epi i₂.hom, ← reassoc_of% hi]
    simp)
  refine ⟨θ, ⟨by rw [hθ₂, hn₀, Iso.hom_inv_id_assoc], by rw [hθ₁, Iso.hom_inv_id_assoc]⟩,
    fun θ' ⟨h₁, h₂⟩ => hθ θ' ⟨by rw [← h₂, Iso.inv_hom_id_assoc], hn _ ⟨by
      rw [← h₁, Iso.inv_hom_id_assoc], ?_⟩⟩⟩
  rw [IsIso.eq_inv_comp, ← h₁, Iso.inv_hom_id_assoc]
  exact (κ.naturality (l.map θ')).symm

variable {a arr e : Cat.{v, max u v}} {dom cod : arr ⟶ a} {κ : dom ⟶ cod} {l r : e ⟶ arr}
  {δ : a ⟶ e}

/-- Maps of arrows are commuting squares. -/
theorem existsUnique_arrow (h : IsGenericArrow κ) {x y : arr}
    (m₀ : dom.toFunctor.obj x ⟶ dom.toFunctor.obj y)
    (m₁ : cod.toFunctor.obj x ⟶ cod.toFunctor.obj y)
    (w : m₀ ≫ κ.toNatTrans.app y = κ.toNatTrans.app x ≫ m₁) :
    ∃! m : x ⟶ y, dom.toFunctor.map m = m₀ ∧ cod.toFunctor.map m = m₁ :=
  existsUnique_of_isWeakCommaSquare h m₀ m₁ (comp_id_ids.2 w)

/-- The second arm of a cospan, as an arrow to the codomain of the first. -/
abbrev middle (κ : dom ⟶ cod) (h : l ≫ cod = r ≫ cod) : r ≫ dom ⟶ l ≫ cod :=
  r ◁ κ ≫ eqToHom h.symm

/-- Maps of cospans are commuting diagrams. -/
theorem existsUnique_cospan (h : IsCospanObject κ l r) {x y : e}
    (m : (r ≫ dom).toFunctor.obj x ⟶ (r ≫ dom).toFunctor.obj y)
    (n : l.toFunctor.obj x ⟶ l.toFunctor.obj y)
    (w : m ≫ (middle κ h.comp_cod).toNatTrans.app y =
      (middle κ h.comp_cod).toNatTrans.app x ≫ cod.toFunctor.map n) :
    ∃! o : x ⟶ y, (r ≫ dom).toFunctor.map o = m ∧ l.toFunctor.map o = n :=
  existsUnique_of_isWeakCommaSquare h.isWeakCommaSquare m n (id_comp_square.2 w)

/-- The arms of the constant diagram are identity arrows. -/
theorem app_eq_eqToHom {i j : a ⟶ arr} (h₀ : i ≫ dom = 𝟙 a) (h₁ : i ≫ cod = 𝟙 a)
    (h : i ◁ κ = eqToHom (h₀.trans h₁.symm)) (hj : j = i) (N : a) :
    κ.toNatTrans.app (j.toFunctor.obj N) =
      eqToHom (congrArg (fun F : a ⟶ a => F.toFunctor.obj N)
        (show j ≫ dom = j ≫ cod by rw [hj, h₀, h₁])) := by
  subst hj
  exact (congrArg (fun m => m.toNatTrans.app N) h).trans (Cat.eqToHom_app _ _ _ N)

theorem _root_.ComplementaryLemmas.IsConstantPair.left (h : IsConstantPair κ l r δ) :
    𝟙 a = (δ ≫ l) ≫ dom := by
  obtain ⟨i, h₀, -, -, hl, -⟩ := h
  rw [hl, h₀]

theorem _root_.ComplementaryLemmas.IsConstantPair.right (h : IsConstantPair κ l r δ) :
    𝟙 a = (δ ≫ r) ≫ dom := by
  obtain ⟨i, h₀, -, -, -, hr⟩ := h
  rw [hr, h₀]

section Legs

variable {X : Cat.{v, max u v}} {c : X ⟶ e} (t : RightLift δ c) (hδ : IsConstantPair κ l r δ)
  (x : X)

/-- The first leg of a limit cone of a cospan. -/
def fstLeg : t.lift.toFunctor.obj x ⟶
    dom.toFunctor.obj (l.toFunctor.obj (c.toFunctor.obj x)) :=
  (eqToHom hδ.left).toNatTrans.app _ ≫
    dom.toFunctor.map (l.toFunctor.map (t.counit.toNatTrans.app x))

/-- The second leg of a limit cone of a cospan. -/
def sndLeg : t.lift.toFunctor.obj x ⟶
    dom.toFunctor.obj (r.toFunctor.obj (c.toFunctor.obj x)) :=
  (eqToHom hδ.right).toNatTrans.app _ ≫
    dom.toFunctor.map (r.toFunctor.map (t.counit.toNatTrans.app x))

end Legs

/-- **Limits of cospans are pullbacks.** -/
theorem isPullbackOfDiagram_iff {X : Cat.{v, max u v}} {c : X ⟶ e} (t : RightLift δ c)
    (h : IsCospanObject κ l r) (hδ : IsConstantPair κ l r δ) :
    IsPullbackOfDiagram κ l r δ t ↔ ∀ x : X, IsPullback (fstLeg t hδ x) (sndLeg t hδ x)
      (κ.toNatTrans.app (l.toFunctor.obj (c.toFunctor.obj x)))
      ((middle κ h.comp_cod).toNatTrans.app (c.toFunctor.obj x)) := by
  obtain ⟨i, h₀, h₁, hi, hl, hr⟩ := id hδ
  have hl' := app_eq_eqToHom h₀ h₁ hi hl
  have hr' := app_eq_eqToHom h₀ h₁ hi hr
  let i₁ : 𝟙 a ≅ (δ ≫ l) ≫ dom := eqToIso hδ.left
  let i₂ : 𝟙 a ≅ (δ ≫ r) ≫ dom := eqToIso hδ.right
  have hK (N : a) : IsIso (κ.toNatTrans.app (l.toFunctor.obj (δ.toFunctor.obj N))) := by
    rw [show κ.toNatTrans.app (l.toFunctor.obj (δ.toFunctor.obj N)) = _ from hl' N]
    infer_instance
  have hm (N : a) : i₁.hom.toNatTrans.app N ≫
      κ.toNatTrans.app (l.toFunctor.obj (δ.toFunctor.obj N)) =
        i₂.hom.toNatTrans.app N ≫ (middle κ h.comp_cod).toNatTrans.app (δ.toFunctor.obj N) :=
    eqToHom_comp_eq ⟨_, Cat.eqToHom_app _ _ hδ.left N⟩ ⟨_, hl' N⟩
      ⟨_, Cat.eqToHom_app _ _ hδ.right N⟩
      ⟨_, (congrArg₂ (· ≫ ·) (hr' N) (Cat.eqToHom_app (r ≫ cod) (l ≫ cod) h.comp_cod.symm
        (δ.toFunctor.obj N))).trans (eqToHom_trans _ _)⟩
  refine (and_iff_right h).trans ((and_iff_right hδ).trans ((rightLift_isAbsKan_iff t).trans
    (forall_comm.trans (forall_congr' fun x => ?_))))
  let L := t.lift.toFunctor.obj x
  let C := c.toFunctor.obj x
  let ε : δ.toFunctor.obj L ⟶ C := t.counit.toNatTrans.app x
  have n₁ {N : a} (s : N ⟶ L) : s ≫ fstLeg t hδ x = i₁.hom.toNatTrans.app N ≫
      dom.toFunctor.map (l.toFunctor.map (δ.toFunctor.map s ≫ ε)) := by
    have : s ≫ i₁.hom.toNatTrans.app L = i₁.hom.toNatTrans.app N ≫
        dom.toFunctor.map (l.toFunctor.map (δ.toFunctor.map s)) := i₁.hom.toNatTrans.naturality s
    exact ((reassoc_of% this) _).trans (congrArg (_ ≫ ·)
      ((l ≫ dom).toFunctor.map_comp (δ.toFunctor.map s) ε).symm)
  have n₂ {N : a} (s : N ⟶ L) : s ≫ sndLeg t hδ x = i₂.hom.toNatTrans.app N ≫
      dom.toFunctor.map (r.toFunctor.map (δ.toFunctor.map s ≫ ε)) := by
    have : s ≫ i₂.hom.toNatTrans.app L = i₂.hom.toNatTrans.app N ≫
        dom.toFunctor.map (r.toFunctor.map (δ.toFunctor.map s)) := i₂.hom.toNatTrans.naturality s
    exact ((reassoc_of% this) _).trans (congrArg (_ ≫ ·)
      ((r ≫ dom).toFunctor.map_comp (δ.toFunctor.map s) ε).symm)
  have hu {N : a} (u₁ : N ⟶ dom.toFunctor.obj (l.toFunctor.obj C))
      (u₂ : N ⟶ dom.toFunctor.obj (r.toFunctor.obj C))
      (hu : u₁ ≫ κ.toNatTrans.app (l.toFunctor.obj C) =
        u₂ ≫ (middle κ h.comp_cod).toNatTrans.app C) :=
    existsUnique_of_constant κ.toNatTrans (middle κ h.comp_cod).toNatTrans
      (existsUnique_arrow h.isGenericArrow) (existsUnique_cospan h) (D := δ.toFunctor.obj N)
      ((Cat.Hom.toNatIso i₁).app N) ((Cat.Hom.toNatIso i₂).app N) (hm N) u₁ u₂ hu
  have w {N : a} (θ : δ.toFunctor.obj N ⟶ C) :
      (i₁.hom.toNatTrans.app N ≫ dom.toFunctor.map (l.toFunctor.map θ)) ≫
        κ.toNatTrans.app (l.toFunctor.obj C) =
      (i₂.hom.toNatTrans.app N ≫ dom.toFunctor.map (r.toFunctor.map θ)) ≫
        (middle κ h.comp_cod).toNatTrans.app C := by
    have w₁ : dom.toFunctor.map (l.toFunctor.map θ) ≫ κ.toNatTrans.app (l.toFunctor.obj C) =
        κ.toNatTrans.app (l.toFunctor.obj (δ.toFunctor.obj N)) ≫
          cod.toFunctor.map (l.toFunctor.map θ) := κ.toNatTrans.naturality (l.toFunctor.map θ)
    have w₂ : dom.toFunctor.map (r.toFunctor.map θ) ≫ (middle κ h.comp_cod).toNatTrans.app C =
        (middle κ h.comp_cod).toNatTrans.app (δ.toFunctor.obj N) ≫
          cod.toFunctor.map (l.toFunctor.map θ) := (middle κ h.comp_cod).toNatTrans.naturality θ
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) w₁).trans ?_)
    refine ((reassoc_of% (hm N)) _).trans ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) w₂)).symm
  refine ⟨fun H => ⟨⟨w ε⟩, ⟨?_⟩⟩, fun H N => ⟨fun s s' hs => ?_, fun θ => ?_⟩⟩
  · have key {N : a} (u₁ : N ⟶ dom.toFunctor.obj (l.toFunctor.obj C))
        (u₂ : N ⟶ dom.toFunctor.obj (r.toFunctor.obj C))
        (h' : u₁ ≫ κ.toNatTrans.app (l.toFunctor.obj C) =
          u₂ ≫ (middle κ h.comp_cod).toNatTrans.app C) :
        ∃! s : N ⟶ L, s ≫ fstLeg t hδ x = u₁ ∧ s ≫ sndLeg t hδ x = u₂ := by
      obtain ⟨θ, ⟨h₁, h₂⟩, hθ⟩ := hu u₁ u₂ h'
      obtain ⟨s, hs : δ.toFunctor.map s ≫ ε = θ⟩ := (H N).2 θ
      exact ⟨s, ⟨(n₁ s).trans (hs ▸ h₁), (n₂ s).trans (hs ▸ h₂)⟩, fun s' hs' => (H N).1
        ((hθ _ ⟨(n₁ s').symm.trans hs'.1, (n₂ s').symm.trans hs'.2⟩).trans hs.symm)⟩
    exact PullbackCone.IsLimit.mk _ (fun s => (key s.fst s.snd s.condition).choose)
      (fun s => (key s.fst s.snd s.condition).choose_spec.1.1)
      (fun s => (key s.fst s.snd s.condition).choose_spec.1.2)
      fun s m h₁ h₂ => (key s.fst s.snd s.condition).choose_spec.2 m ⟨h₁, h₂⟩
  · have hs' : δ.toFunctor.map s ≫ ε = δ.toFunctor.map s' ≫ ε := hs
    exact H.hom_ext (by rw [n₁, n₁, hs']) (by rw [n₂, n₂, hs'])
  · obtain ⟨_, -, hθ⟩ := hu _ _ (w θ)
    refine ⟨H.lift _ _ (w θ), (hθ _ ⟨?_, ?_⟩).trans (hθ θ ⟨rfl, rfl⟩).symm⟩
    · exact (n₁ _).symm.trans (H.lift_fst _ _ _)
    · exact (n₂ _).symm.trans (H.lift_snd _ _ _)

end ComplementaryLemmas.CategoryComma
