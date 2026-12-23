import Canon.AlgebraicTopology.Quasicategory.Operad.NonSymmetric.Bimodule
import Canon.AlgebraicTopology.Quasicategory.Monoidal.DeltaPow


universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory

noncomputable section

namespace SSet

def IsInertDeltaPowOpEdge {n : ℕ} (e : (nerveDeltaPowOp.{u} n) _⦋1⦌) : Prop :=
  ∀ k, SimplexCategory.IsInert ((AsSmall.down.map e.hom.unop) k)

def IsDeltaPowInertEdge {n : ℕ} {M : SSet.{u}} (π : M ⟶ nerveDeltaPowOp.{u} n)
    (e : M _⦋1⦌) : Prop :=
  IsInertDeltaPowOpEdge (π.app _ e) ∧ IsCocartesianEdge π e

def deltaPowOperadAlgebras {n : ℕ} {M N : SSet.{u}} (π : M ⟶ nerveDeltaPowOp.{u} n)
    (ρ : N ⟶ nerveDeltaPowOp.{u} n) : (relativeFunctorSpace π ρ).Subcomplex :=
  edgePreservingFunctors π ρ (IsDeltaPowInertEdge π) (IsDeltaPowInertEdge ρ)

def nerveDeltaPowOpHead (n : ℕ) : nerveDeltaPowOp.{u} (n + 1) ⟶ deltaOpNerve.{u} where
  app _ := ↾fun x => ULift.up (x ⋙ (AsSmall.down ⋙ Pi.eval (fun _ => SimplexCategory) 0).op)

def nerveDeltaPowOpTail (n : ℕ) : nerveDeltaPowOp.{u} (n + 1) ⟶ nerveDeltaPowOp.{u} n :=
  nerveMap (AsSmall.down ⋙ Pi.comap (fun _ => SimplexCategory) Fin.succ ⋙ AsSmall.up).op

def nerveDeltaPowOpSplit (n : ℕ) :
    nerveDeltaPowOp.{u} (n + 1) ⟶ deltaOpNerve.{u} ⊗ nerveDeltaPowOp.{u} n :=
  CartesianMonoidalCategory.lift (nerveDeltaPowOpHead n) (nerveDeltaPowOpTail n)

theorem isInertDeltaPowOpEdge_iff_head_tail {n : ℕ} (e : (nerveDeltaPowOp.{u} (n + 1)) _⦋1⦌) :
    IsInertDeltaPowOpEdge e ↔
      IsInertDeltaOpEdge ((nerveDeltaPowOpHead n).app _ e) ∧
        IsInertDeltaPowOpEdge ((nerveDeltaPowOpTail n).app _ e) :=
  Fin.forall_fin_succ

def deltaPowConsFunctor (n : ℕ) :
    SimplexCategoryᵒᵖ × (AsSmall.{u} (Fin n → SimplexCategory))ᵒᵖ ⥤
      (AsSmall.{u} (Fin (n + 1) → SimplexCategory))ᵒᵖ where
  obj p := op (AsSmall.up.obj (Fin.cons p.1.unop (AsSmall.down.obj p.2.unop)))
  map {p q} g := Quiver.Hom.op (AsSmall.up.map (show
      (Fin.cons q.1.unop (AsSmall.down.obj q.2.unop) : Fin (n + 1) → SimplexCategory) ⟶
        Fin.cons p.1.unop (AsSmall.down.obj p.2.unop) from
      fun i => Fin.cases (motive := fun i =>
        (Fin.cons q.1.unop (AsSmall.down.obj q.2.unop) : Fin (n + 1) → SimplexCategory) i ⟶
          (Fin.cons p.1.unop (AsSmall.down.obj p.2.unop) : Fin (n + 1) → SimplexCategory) i)
        g.1.unop (fun k => (AsSmall.down.map g.2.unop) k) i))
  map_id p := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl
  map_comp g h := by
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> rfl

def nerveDeltaPowOpJoin (n : ℕ) :
    deltaOpNerve.{u} ⊗ nerveDeltaPowOp.{u} n ⟶ nerveDeltaPowOp.{u} (n + 1) where
  app _ := ↾fun xy => (xy.1.down.prod' xy.2) ⋙ deltaPowConsFunctor n

theorem deltaPowConsFunctor_head_tail (n : ℕ) :
    ((AsSmall.down ⋙ Pi.eval (fun _ => SimplexCategory) 0).op.prod'
      (AsSmall.down ⋙ Pi.comap (fun _ => SimplexCategory) Fin.succ ⋙ AsSmall.up).op) ⋙
        deltaPowConsFunctor.{u} n = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun X => ?_) (fun X Y g => ?_)
  · obtain ⟨⟨q⟩⟩ := X
    change op (AsSmall.up.obj (Fin.cons (q 0) (fun k => q k.succ))) = op ⟨q⟩
    rw [show (Fin.cons (q 0) (fun k => q k.succ) : Fin (n + 1) → SimplexCategory) = q from
      Fin.cons_self_tail q]
    rfl
  · obtain ⟨⟨q⟩⟩ := X
    obtain ⟨⟨r⟩⟩ := Y
    apply Quiver.Hom.unop_inj
    apply ULift.ext
    funext i
    simp only [Functor.comp_map, Functor.prod'_map, Functor.id_map, unop_comp, eqToHom_unop,
      down_comp, eqToHom_down, Pi.comp_apply, CategoryTheory.Functor.eqToHom_proj]
    refine Fin.cases ?_ (fun k => ?_) i
    · change g.unop.down 0 = eqToHom rfl ≫ g.unop.down 0 ≫ eqToHom rfl
      simp
    · change g.unop.down k.succ = eqToHom rfl ≫ g.unop.down k.succ ≫ eqToHom rfl
      simp

def nerveDeltaPowOpSplitIso (n : ℕ) :
    nerveDeltaPowOp.{u} (n + 1) ≅ deltaOpNerve.{u} ⊗ nerveDeltaPowOp.{u} n where
  hom := nerveDeltaPowOpSplit n
  inv := nerveDeltaPowOpJoin n
  hom_inv_id := by
    ext k x
    change x ⋙ (((AsSmall.down ⋙ Pi.eval (fun _ => SimplexCategory) 0).op.prod'
      (AsSmall.down ⋙ Pi.comap (fun _ => SimplexCategory) Fin.succ ⋙ AsSmall.up).op) ⋙
        deltaPowConsFunctor.{u} n) = x
    rw [deltaPowConsFunctor_head_tail]
    rfl
  inv_hom_id := by
    ext k ⟨x, y⟩ <;> rfl

end SSet


namespace SSet.NerveHorn

section Arrows
variable {D : Type u} [Category.{u} D]

theorem arrow_conj {X Y X' Y' : D} (f : X ⟶ Y) (p : X' = X) (q : Y = Y') :
    Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q; simp

theorem arrow_comp {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (u : Y₀ ⟶ Y₁)
    (v : Y₁ ⟶ Y₂) (hf : Arrow.mk f = Arrow.mk u) (hg : Arrow.mk g = Arrow.mk v) :
    Arrow.mk (f ≫ g) = Arrow.mk (u ≫ v) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, rfl, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h₂
  rw [h, h₂]

theorem arrow_map {E : Type u} [Category.{u} E] (P : D ⥤ E) {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (P.map f) = Arrow.mk (P.map g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

theorem arrow_eq {X Y : D} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) : f = g :=
  (Arrow.mk_inj _ _).1 h

end Arrows

def IsStrongCocart {D E : Type u} [Category.{u} D] [Category.{u} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : Prop :=
  ∀ {z : D} (g : x ⟶ z) (β : P.obj y ⟶ P.obj z), P.map f ≫ β = P.map g →
    ∃! h : y ⟶ z, f ≫ h = g ∧ P.map h = β

theorem IsStrongCocart.of_arrow {D E : Type u} [Category.{u} D] [Category.{u} E] {P : D ⥤ E}
    {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : IsStrongCocart P f)
    (h : Arrow.mk f' = Arrow.mk f) : IsStrongCocart P f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type u} [Category.{u} D] [Category.{u} E] {n : ℕ}

def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ 0 ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, 0] : SSet.{u}) ⟶ nerve D)

def ar {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, 0] : SSet.{u}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

theorem ar_eq_of {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌)
    (t' : (Λ[n + 2, 0] : SSet.{u}) _⦋d'⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (l l' : Fin (d' + 1)) (h' : l ≤ l') (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') :
    ar σ t k k' h = ar σ t' l l' h' := by
  have h₁ := ar_map σ t (SimplexCategory.mkOfLe k k' h) 0 1 (Fin.zero_le _)
  have h₂ := ar_map σ t' (SimplexCategory.mkOfLe l l' h') 0 1 (Fin.zero_le _)
  have he : (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.mkOfLe k k' h).op t =
      (Λ[n + 2, 0] : SSet.{u}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [he] at h₁
  exact h₂.symm.trans h₁ |>.symm

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun h => by
  simpa [Fin.ext_iff] using congrArg Fin.val h

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp at this

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp at this

def jOf (b : Fin (n + 3)) : Fin (n + 3) := if b = 1 then 2 else 1

theorem jOf_ne_zero (b : Fin (n + 3)) : jOf b ≠ 0 := by
  unfold jOf; split_ifs; exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (b : Fin (n + 3)) : jOf b ≠ b := by
  unfold jOf; split_ifs with h
  · rw [h]; exact one_ne_two'.symm
  · exact Ne.symm h

def vtx (a : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_zero a, fun _ => (jOf_ne a).symm⟩

def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

theorem obj_eq {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, 0] : SSet.{u}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) : V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (hm : ∃ j, j ≠ 0 ∧ j ≠ t.1 k ∧ j ≠ t.1 k') :
    ar σ t k k' h = Arrow.mk (A σ (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 h) hm) := by
  exact (ar_eq_of σ t _ k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem A_self (a : Fin (n + 3)) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ a) :
    A σ a a le_rfl hm = 𝟙 _ := by
  refine arrow_eq ?_
  exact (ar_eq_A σ (vtx a) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((σ.app _ (vtx a)).map_id 0))

theorem A_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (h0 : j ≠ 0) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
    A σ a b hab ⟨j, h0, ha, hb⟩ ≫ A σ b c hbc ⟨j, h0, hb, hc⟩ =
      A σ a c (hab.trans hbc) ⟨j, h0, ha, hc⟩ := by
  let T := hs (SimplexCategory.mkOfLeComp a b c hab hbc) ⟨j, h0, fun k => by
    fin_cases k; exacts [ha.symm, hb.symm, hc.symm]⟩
  have h01 := ar_eq_A σ T 0 1 (by decide) ⟨j, h0, ha, hb⟩
  have h12 := ar_eq_A σ T 1 2 (by decide) ⟨j, h0, hb, hc⟩
  have h02 := ar_eq_A σ T 0 2 (by decide) ⟨j, h0, ha, hc⟩
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((σ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem jOf_ne_of {a b : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ b) : jOf b ≠ a := by
  unfold jOf; split_ifs with hb
  · subst hb
    intro h
    have h₁ : a.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hab
    have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa using h'))
    have h₃ := congrArg Fin.val h
    rw [Fin.val_two] at h₃
    omega
  · exact Ne.symm ha

theorem eq_zero_of_le_one {a : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ 1) : a = 0 := by
  have h₁ : a.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hab
  have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa using h'))
  exact Fin.ext (by rw [Fin.val_zero]; omega)

end Horn

section Lift
variable {D E : Type u} [Category.{u} D] [Category.{u} E] (P : D ⥤ E)

theorem isCocartesianEdge_nerveMap {x y : D} (f : x ⟶ y) (hf : IsStrongCocart P f) :
    IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) := by
  intro n σ τ hσ sq
  obtain ⟨G, rfl⟩ := yonedaEquiv.symm.surjective τ
  have hP : ∀ {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{u}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k'),
      Arrow.mk (P.map (ar σ t k k' h).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply t.1 h))) := fun t k k' h =>
    congrArg (fun φ => Arrow.mk ((φ.app _ t : ComposableArrows E _).map (homOfLE h))) sq.w
  have PV : ∀ a, P.obj (V σ a) = G.obj a := fun a =>
    congrArg Arrow.left (hP (vtx a) 0 0 le_rfl)
  have hPA : ∀ a b hab hm,
      Arrow.mk (P.map (A σ a b hab hm)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab hm
    exact (arrow_map P (ar_eq_A σ (edg a b hab hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (hP (edg a b hab hm) 0 1 (Fin.zero_le 1))
  have hm01 : ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', one_ne_two'.symm⟩
  have hA01 : IsStrongCocart P (A σ 0 1 (Fin.zero_le 1) hm01) := by
    refine hf.of_arrow ((ar_eq_A σ (edg 0 1 (Fin.zero_le 1) hm01) 0 1 (Fin.zero_le 1)
      hm01).symm.trans ?_)
    have he : horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) hm01 :=
      Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    unfold ar
    rw [← he, hσ]
    rfl
  let β : ∀ b, (1 : Fin (n + 3)) ≤ b → (P.obj (V σ 1) ⟶ P.obj (V σ b)) := fun b hb =>
    eqToHom (PV 1) ≫ G.map (homOfLE hb) ≫ eqToHom (PV b).symm
  have hmb : ∀ b : Fin (n + 3), ∃ j, j ≠ 0 ∧ j ≠ (0 : Fin (n + 3)) ∧ j ≠ b := fun b =>
    ⟨jOf b, jOf_ne_zero b, jOf_ne_zero b, jOf_ne b⟩
  have hex : ∀ b (hb : (1 : Fin (n + 3)) ≤ b), ∃! h : V σ 1 ⟶ V σ b,
      A σ 0 1 (Fin.zero_le 1) hm01 ≫ h = A σ 0 b (Fin.zero_le b) (hmb b) ∧
        P.map h = β b hb := by
    intro b hb
    refine hA01 _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (hPA _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (hPA _ _ _ _).symm
    exact congrArg Arrow.mk (G.map_comp _ _).symm
  choose H hH using hex
  let L : ∀ a b : Fin (n + 3), a ≤ b → (V σ a ⟶ V σ b) := fun a b hab =>
    if ha : a = 1 then eqToHom (congrArg (V σ) ha) ≫ H b (ha ▸ hab) ≫ 𝟙 _
    else A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩
  have L1 : ∀ b hb, L 1 b hb = H b hb := fun b hb => by
    simp only [L, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have L2 : ∀ a b hab (ha : a ≠ 1), L a b hab =
      A σ a b hab ⟨jOf b, jOf_ne_zero b, jOf_ne_of ha hab, jOf_ne b⟩ := fun a b hab ha => by
    simp only [L, dif_neg ha]
  have LA : ∀ a b hab (j : Fin (n + 3)) (hj0 : j ≠ 0) (hja : j ≠ a) (hjb : j ≠ b),
      L a b hab = A σ a b hab ⟨j, hj0, hja, hjb⟩ := by
    intro a b hab j hj0 hja hjb
    by_cases ha : a = 1
    · subst ha
      rw [L1]
      refine ((hH b hab).2 _ ⟨A_comp σ 0 1 b (Fin.zero_le 1) hab j hj0 hj0 hja hjb,
        arrow_eq ((hPA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [L2 a b hab ha]
  have PL : ∀ a b hab, Arrow.mk (P.map (L a b hab)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab
    by_cases ha : a = 1
    · subst ha
      rw [L1, (hH b hab).1.2, arrow_conj]
    · rw [L2 a b hab ha]; exact hPA _ _ _ _
  have key0 : ∀ b c (hbc : b ≤ c), A σ 0 b (Fin.zero_le b) (hmb b) ≫ L b c hbc =
      A σ 0 c (Fin.zero_le c) (hmb c) := by
    intro b c hbc
    by_cases hb : b = 1
    · subst hb
      rw [L1]; exact (hH c hbc).1.1
    · rw [L2 b c hbc hb]
      exact A_comp σ 0 b c _ hbc (jOf c) (jOf_ne_zero c) (jOf_ne_zero c) (jOf_ne_of hb hbc)
        (jOf_ne c)
  let l : ComposableArrows D (n + 2) :=
    { obj := V σ
      map := fun {a b} φ => L a b (leOfHom φ)
      map_id := fun a => by
        by_cases ha : a = 1
        · subst ha
          rw [L1]
          refine ((hH 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [β]
          erw [G.map_id]
          simp
        · rw [L2 a a le_rfl ha]; exact A_self σ a _
      map_comp := fun {a b c} φ ψ => by
        have hab := leOfHom φ
        have hbc := leOfHom ψ
        by_cases ha : a = 1
        · subst ha
          rw [L1, L1]
          refine ((hH c _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hH b hab).1.1]; exact key0 b c hbc
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (G.map (homOfLE hab)) _ ?_ (PL b c hbc)).trans ?_
            · rw [← L1 b hab]; exact PL 1 b hab
            · exact (congrArg Arrow.mk (G.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hb : b = 1
          · subst hb
            obtain rfl := eq_zero_of_le_one ha hab
            rw [L2 0 c _ ha, L2 0 1 _ ha, L1]
            exact (hH c hbc).1.1.symm
          · rw [L2 a b hab ha, L2 b c hbc hb, L2 a c _ ha]
            exact (A_comp σ a b c hab hbc (jOf c) (jOf_ne_zero c) (jOf_ne_of ha (hab.trans hbc))
              (jOf_ne_of hb hbc) (jOf_ne c)).symm }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve D) (n := ⦋n + 2⦌)).symm l) ?_ ?_)
  · ext m t
    induction m using Opposite.rec with | op m => ?_
    obtain ⟨d⟩ := m
    obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
    show (_ : ComposableArrows D d) = _
    refine CategoryTheory.Functor.ext (fun k => (obj_eq σ t k).symm) (fun k k' φ => ?_)
    have hjk : ∀ k, j ≠ t.1 k := fun k h => hj ⟨k, h.symm⟩
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (LA (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 (leOfHom φ)) j hj0 (hjk k)
        (hjk k'))).trans (ar_eq_A σ t k k' (leOfHom φ) ⟨j, hj0, hjk k, hjk k'⟩).symm)
    exact h
  · apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    show (_ : ComposableArrows E (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun a => PV a) (fun a b φ => ?_)
    obtain ⟨_, _, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 (PL a b (leOfHom φ))
    exact h

end Lift

end SSet.NerveHorn

namespace SSet

theorem isStrongCocart_sliceForgetFunctor
    {x y : AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ} (f : x ⟶ y) :
    NerveHorn.IsStrongCocart (AsSmall.down ⋙ (Over.forget ⦋1⦌).op ⋙ AsSmall.up) f := by
  intro z g β hβ
  have h1 : β.down.unop ≫ f.down.unop.left = g.down.unop.left :=
    congrArg (fun k => k.down.unop) hβ
  have hw : β.down.unop ≫ (AsSmall.down.obj y).unop.hom = (AsSmall.down.obj z).unop.hom := by
    have w1 : f.down.unop.left ≫ (AsSmall.down.obj x).unop.hom =
        (AsSmall.down.obj y).unop.hom := Over.w f.down.unop
    have w2 : g.down.unop.left ≫ (AsSmall.down.obj x).unop.hom =
        (AsSmall.down.obj z).unop.hom := Over.w g.down.unop
    rw [← w1, ← w2, ← h1]
    exact (Category.assoc _ _ _).symm
  refine ⟨⟨(Over.homMk β.down.unop hw).op⟩, ⟨?_, rfl⟩, ?_⟩
  · apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    exact h1
  · rintro h' ⟨-, hP⟩
    apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    exact congrArg (fun k => k.down.unop) hP

theorem isCocartesianEdge_sliceForget
    (e : (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ)) _⦋1⦌) :
    IsCocartesianEdge sliceForget.{u} e := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact NerveHorn.isCocartesianEdge_nerveMap _ f (isStrongCocart_sliceForgetFunctor f)

theorem isCocartesianEdge_comp_iso {C X Y : SSet.{u}} (p : C ⟶ X) (i : X ⟶ Y) [IsIso i]
    (e : C _⦋1⦌) : IsCocartesianEdge (p ≫ i) e ↔ IsCocartesianEdge p e := by
  constructor
  · intro h n σ τ hσ sq
    obtain ⟨⟨l⟩⟩ := h n σ (τ ≫ i) hσ ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
    exact ⟨⟨CommSq.LiftStruct.mk l.l l.fac_left
      ((cancel_mono i).1 (by rw [Category.assoc, l.fac_right]))⟩⟩
  · intro h n σ τ hσ sq
    obtain ⟨⟨l⟩⟩ := h n σ (τ ≫ inv i) hσ ⟨by
      rw [← Category.assoc _ τ, ← sq.w, Category.assoc, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]⟩
    exact ⟨⟨CommSq.LiftStruct.mk l.l l.fac_left (by
      rw [← Category.assoc, l.fac_right, Category.assoc, IsIso.inv_hom_id, Category.comp_id])⟩⟩

instance isIso_deltaOpNerveOfAsSmall : IsIso deltaOpNerveOfAsSmall.{u} :=
  ⟨⟨asSmallOfDeltaOpNerve, by ext; rfl, by ext; rfl⟩⟩

theorem isCocartesianEdge_bimodulePatternProj
    (e : (nerve (AsSmall.{u} (Over (⦋1⦌ : SimplexCategory))ᵒᵖ)) _⦋1⦌) :
    IsCocartesianEdge bimodulePatternProj.{u} e :=
  (isCocartesianEdge_comp_iso _ _ e).2 (isCocartesianEdge_sliceForget e)

theorem isPlanarInertEdge_bimoduleEndpoint (ε : Fin 2) (e : deltaOpNerve.{u} _⦋1⦌)
    (he : IsPlanarInertEdge (𝟙 deltaOpNerve.{u}) e) :
    IsPlanarInertEdge bimodulePatternProj.{u} ((bimoduleEndpoint ε).app _ e) :=
  ⟨he.1, isCocartesianEdge_bimodulePatternProj _⟩

theorem relativeFunctorSpace.toHom_precomp {A A' S C : SSet.{u}} {f : A ⟶ S} {f' : A' ⟶ S}
    (g : A' ⟶ A) (h : g ≫ f = f') (q : C ⟶ S) (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp g h q).app _ v) =
      g ≫ relativeFunctorSpace.toHom v := by
  have e : (pullback.fst _ _ : relativeFunctorSpace f' q ⟶ _).app _
      ((relativeFunctorSpace.precomp g h q).app _ v) =
        ((MonoidalClosed.pre g).app C).app _
          ((pullback.fst _ _ : relativeFunctorSpace f q ⟶ _).app _ v) := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, relativeFunctorSpace.precomp,
      pullback.lift_fst, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [relativeFunctorSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, homOfVertex, e,
    ← yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
    whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq, ← Category.assoc,
    CartesianMonoidalCategory.lift_whiskerRight, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift, Category.id_comp, Category.comp_id,
    stdSimplex.isTerminalObj₀.hom_ext (g ≫ stdSimplex.isTerminalObj₀.from A)]

theorem isPlanarInertEdge_of_mem_planarOperadAlgebras {M N : SSet.{u}}
    {π : M ⟶ deltaOpNerve.{u}} {ρ : N ⟶ deltaOpNerve.{u}} {v : (relativeFunctorSpace π ρ) _⦋0⦌}
    (hv : v ∈ (planarOperadAlgebras π ρ).obj (op ⦋0⦌)) (e : M _⦋1⦌)
    (he : IsPlanarInertEdge π e) :
    IsPlanarInertEdge ρ ((relativeFunctorSpace.toHom v).app _ e) := by
  simp only [planarOperadAlgebras, edgePreservingFunctors, Subcomplex.largestWith,
    Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hv
  obtain ⟨_, ⟨B, hB, rfl⟩, hvB⟩ := hv
  exact hB v hvB e he

theorem range_monoidalBimodulesEnd_le {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u}) (ε : Fin 2) :
    Subcomplex.range ((monoidalBimodules q).ι ≫
      relativeFunctorSpace.precomp (bimoduleEndpoint ε) (bimoduleEndpoint_comp_proj ε) q) ≤
        planarOperadAlgebras (𝟙 deltaOpNerve.{u}) q := by
  refine le_sSup fun s hs => ?_
  obtain ⟨w, rfl⟩ := hs
  intro e he
  change IsPlanarInertEdge q ((relativeFunctorSpace.toHom ((relativeFunctorSpace.precomp
    (bimoduleEndpoint ε) (bimoduleEndpoint_comp_proj ε) q).app _ w.1)).app _ e)
  rw [relativeFunctorSpace.toHom_precomp]
  exact isPlanarInertEdge_of_mem_planarOperadAlgebras w.2 _
    (isPlanarInertEdge_bimoduleEndpoint ε e he)

def monoidalBimodulesRestrictAlg {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u}) :
    (monoidalBimodules q : SSet.{u}) ⟶
      (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) q : SSet.{u}) ⊗
        (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) q : SSet.{u}) :=
  CartesianMonoidalCategory.lift
    (Subcomplex.lift _ (range_monoidalBimodulesEnd_le q 0))
    (Subcomplex.lift _ (range_monoidalBimodulesEnd_le q 1))

theorem monoidalBimodulesRestrictAlg_ι {C : SSet.{u}} (q : C ⟶ deltaOpNerve.{u}) :
    monoidalBimodulesRestrictAlg q ≫ ((planarOperadAlgebras (𝟙 deltaOpNerve.{u}) q).ι ⊗ₘ
      (planarOperadAlgebras (𝟙 deltaOpNerve.{u}) q).ι) = monoidalBimodulesRestrict q := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [monoidalBimodulesRestrictAlg, monoidalBimodulesRestrict]


def algInternalHomBase {O : SSet.{u}} (π : O ⟶ deltaOpNerve.{u}) (n : ℕ) :
    nerveDeltaPowOp.{u} n ⟶ (ihom O).obj (nerveDeltaPowOp.{u} (n + 1)) :=
  MonoidalClosed.curry ((π ▷ nerveDeltaPowOp.{u} n) ≫ nerveDeltaPowOpJoin n)

def algInternalHomTotal {O C : SSet.{u}} (π : O ⟶ deltaOpNerve.{u}) {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) : SSet.{u} :=
  pullback ((ihom O).map p) (algInternalHomBase π n)

def algInternalHom {O C : SSet.{u}} (π : O ⟶ deltaOpNerve.{u}) {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) : (algInternalHomTotal π p).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ e, IsPlanarInertEdge π e →
    IsDeltaPowInertEdge p ((homOfVertex
      ((pullback.fst ((ihom O).map p) (algInternalHomBase π n)).app _ v)).app _ e)

def algInternalHomProj {O C : SSet.{u}} (π : O ⟶ deltaOpNerve.{u}) {n : ℕ}
    (p : C ⟶ nerveDeltaPowOp.{u} (n + 1)) :
    (algInternalHom π p : SSet.{u}) ⟶ nerveDeltaPowOp.{u} n :=
  (algInternalHom π p).ι ≫ pullback.snd _ _

end SSet
