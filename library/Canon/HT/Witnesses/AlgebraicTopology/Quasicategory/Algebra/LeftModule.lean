import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.Models.CommFunctorSpace


open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule

section Arrows
variable {D : Type} [Category.{0} D]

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

theorem arrow_map {E : Type} [Category.{0} E] (P : D ⥤ E) {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (P.map f) = Arrow.mk (P.map g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

theorem arrow_eq {X Y : D} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) : f = g :=
  (Arrow.mk_inj _ _).1 h

end Arrows

def IsStrongCocart {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : Prop :=
  ∀ {z : D} (g : x ⟶ z) (β : P.obj y ⟶ P.obj z), P.map f ≫ β = P.map g →
    ∃! h : y ⟶ z, f ≫ h = g ∧ P.map h = β

theorem IsStrongCocart.of_arrow {D E : Type} [Category.{0} D] [Category.{0} E] {P : D ⥤ E}
    {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : IsStrongCocart P f)
    (h : Arrow.mk f' = Arrow.mk f) : IsStrongCocart P f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {n : ℕ}

def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ 0 ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve D)

def ar {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, 0] : SSet.{0}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

theorem ar_eq_of {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌)
    (t' : (Λ[n + 2, 0] : SSet.{0}) _⦋d'⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (l l' : Fin (d' + 1)) (h' : l ≤ l') (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') :
    ar σ t k k' h = ar σ t' l l' h' := by
  have h₁ := ar_map σ t (SimplexCategory.mkOfLe k k' h) 0 1 (Fin.zero_le _)
  have h₂ := ar_map σ t' (SimplexCategory.mkOfLe l l' h') 0 1 (Fin.zero_le _)
  have he : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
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

def vtx (a : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_zero a, fun _ => (jOf_ne a).symm⟩

def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

theorem obj_eq {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) : V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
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
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

theorem isCocartesianEdge_nerveMap {x y : D} (f : x ⟶ y) (hf : IsStrongCocart P f) :
    IsCocartesianEdge (nerveMap P) (ComposableArrows.mk₁ f : (nerve D) _⦋1⦌) := by
  intro n σ τ hσ sq
  obtain ⟨G, rfl⟩ := yonedaEquiv.symm.surjective τ
  have hP : ∀ {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k'),
      Arrow.mk (P.map (ar σ t k k' h).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply t.1 h))) := fun t k k' h =>
    congrArg (fun φ => Arrow.mk ((φ.app _ t : ComposableArrows E _).map (homOfLE h))) sq.w
  have PV : ∀ a, P.obj (V σ a) = G.obj a := fun a =>
    congrArg Arrow.left (hP (vtx a) 0 0 le_rfl)
  have hPA : ∀ a b hab hm, Arrow.mk (P.map (A σ a b hab hm)) = Arrow.mk (G.map (homOfLE hab)) := by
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

section Ho
variable {D : Type} [Category.{0} D]

abbrev hoToCat (D : Type) [Category.{0} D] : hoFunctor.obj (nerve D) ⥤ D :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve D)))

theorem hoToCat_eq : (Truncated.nerve₂Adj.counit.app (Cat.of D)).toFunctor = hoToCat D := rfl

instance : (hoToCat D).Faithful := by
  have : IsIso Truncated.nerve₂Adj.{0}.counit :=
    Adjunction.counit_isIso_of_R_fully_faithful Truncated.nerve₂Adj
  have h := congrArg Cat.Hom.toFunctor
    (IsIso.hom_inv_id (Truncated.nerve₂Adj.counit.app (Cat.of D)))
  exact Functor.Faithful.of_comp_eq (G := (inv (Truncated.nerve₂Adj.counit.app
    (Cat.of D))).toFunctor) (H := 𝟭 _) (ℋ := ⟨fun h => h⟩) h

theorem hoToCat_map {x y : D} (f : x ⟶ y) :
    (hoToCat D).map (hoHom (nerve.edgeMk f)) = f := by
  exact (Truncated.HomotopyCategory.descOfTruncation_map_homMk _ _).trans
    (nerve.homEquiv_edgeMk f)

end Ho

section Transfer

def up (X : SSet.{0}) : X ⟶ uliftFunctor.{0}.obj X where
  app _ := TypeCat.ofHom ULift.up

def down (X : SSet.{0}) : uliftFunctor.{0}.obj X ⟶ X where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (X : SSet.{0}) : up X ≫ down X = 𝟙 X := rfl

theorem down_up (X : SSet.{0}) : down X ≫ up X = 𝟙 _ := rfl

theorem isCocartesianEdge_comp_up {X Y : SSet.{0}} (p : X ⟶ Y) (e : X _⦋1⦌)
    (h : IsCocartesianEdge p e) : IsCocartesianEdge (p ≫ up Y) e := by
  intro n σ τ he sq
  have w : σ ≫ p = Λ[n + 2, 0].ι ≫ τ ≫ down Y := by
    rw [← Category.assoc, ← sq.w, Category.assoc, Category.assoc, up_down, Category.comp_id]
  obtain ⟨⟨l⟩⟩ := h n σ (τ ≫ down Y) he ⟨w⟩
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk l.l l.fac_left (by
    rw [← Category.assoc, l.fac_right, Category.assoc, down_up, Category.comp_id]))

end Transfer

section Model

theorem list_eq {k : ℕ} {l : List (Fin k)} (hl : l.Nodup) (i₀ : Fin k) (P : Prop) [Decidable P]
    (h : ∀ i, i ∈ l ↔ i = i₀ ∧ P) : l = if P then [i₀] else [] := by
  match l, hl with
  | [], _ => split_ifs with hP
             · exact absurd ((h i₀).2 ⟨rfl, hP⟩) (by simp)
             · rfl
  | [a], _ =>
    obtain ⟨rfl, hP⟩ := (h a).1 (by simp)
    rw [if_pos hP]
  | a :: b :: l, hl =>
    obtain ⟨rfl, -⟩ := (h a).1 (by simp)
    obtain ⟨rfl, -⟩ := (h b).1 (by simp)
    simp at hl

def push {m n : ℕ} (f : Ass.Hom m n) (s : Fin m → ℤ) (j : Fin n) : ℤ := ((f.fibre j).map s).sum

def sumFunctor : Assoc ⥤ Type where
  obj n := Fin (show ℕ from n) → ℤ
  map f := TypeCat.ofHom (push f)
  map_id n := by
    ext s j
    change (([j] : List (Fin _)).map s).sum = s j
    simp
  map_comp f g := by
    ext s k
    change (((Ass.Hom.fibre g k).flatMap (Ass.Hom.fibre f)).map s).sum =
      ((Ass.Hom.fibre g k).map (push f s)).sum
    induction Ass.Hom.fibre g k with
    | nil => rfl
    | cons j l ih => simp [List.flatMap_cons, ih, push]

abbrev modF : LM ⥤ Type := LM.toAss ⋙ sumFunctor

abbrev Ob : Type := modF.Elements

abbrev PiF : Ob ⥤ FinPointed := CategoryOfElements.π modF ⋙ LM.toAss ⋙ Ass.toFinPointed

abbrev eHom {x y : LM} (α : x ⟶ y) (s : modF.obj x) :
    modF.elementsMk x s ⟶ modF.elementsMk y (modF.map α s) :=
  CategoryOfElements.homMk _ _ α rfl

end Model

section Morphism

theorem assHom_ext_fibre {m n : ℕ} {f g : Ass.Hom m n} (h : f.fibre = g.fibre) : f = g := by
  have key : ∀ x, f.toFinPointed.hom.toFun x = g.toFinPointed.hom.toFun x := by
    intro x
    cases x with
    | none => exact (f.toFinPointed.hom.map_point).trans g.toFinPointed.hom.map_point.symm
    | some i =>
      cases hf : f.toFinPointed.hom.toFun (some i) with
      | none =>
        cases hg : g.toFinPointed.hom.toFun (some i) with
        | none => rfl
        | some j =>
          have := (g.mem_fibre i j).2 hg
          rw [← h, f.mem_fibre, hf] at this
          exact absurd this (by simp)
      | some j =>
        have := (f.mem_fibre i j).2 hf
        rw [h, g.mem_fibre] at this
        exact this.symm
  refine Ass.Hom.ext ?_ h
  ext x a
  change f.toFinPointed.hom.toFun x = some a ↔ g.toFinPointed.hom.toFun x = some a
  rw [key]

def assOfOne {n : ℕ} (β : FinPointed.of 1 ⟶ FinPointed.of n) : Ass.Hom 1 n where
  toFinPointed := β
  fibre k := if β.hom.toFun (some 0) = some k then [0] else []
  nodup k := by split_ifs <;> simp
  mem_fibre i k := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    split_ifs with h <;> simp [h]

theorem assOfOne_fibre {n : ℕ} (β : FinPointed.of 1 ⟶ FinPointed.of n) (k : Fin n) :
    (assOfOne β).fibre k = if β.hom.toFun (some 0) = some k then [0] else [] := rfl

theorem eq_assOfOne {n : ℕ} (f : Ass.Hom 1 n) : f = assOfOne f.toFinPointed :=
  assHom_ext_fibre (funext fun k => list_eq (f.nodup k) 0 _ fun i => by
    rw [f.mem_fibre, Subsingleton.elim i 0]; simp)

theorem fibre_of_comp {m n : ℕ} (α : Ass.Hom m 1) (i₀ : Fin m) (hα : α.fibre 0 = [i₀])
    (g : Ass.Hom m n) (β : FinPointed.of 1 ⟶ FinPointed.of n)
    (h : α.toFinPointed ≫ β = g.toFinPointed) (k : Fin n) :
    g.fibre k = if β.hom.toFun (some 0) = some k then [i₀] else [] := by
  refine list_eq (g.nodup k) i₀ _ fun i => ?_
  rw [g.mem_fibre, ← h]
  change β.hom.toFun (α.toFinPointed.hom.toFun (some i)) = some k ↔ _
  by_cases hi : i = i₀
  · subst hi
    have : α.toFinPointed.hom.toFun (some i) = some 0 := (α.mem_fibre i 0).1 (by simp [hα])
    simp [this]
  · have : α.toFinPointed.hom.toFun (some i) = none := by
      cases hx : α.toFinPointed.hom.toFun (some i) with
      | none => rfl
      | some j =>
        obtain rfl : j = 0 := Subsingleton.elim _ _
        have := (α.mem_fibre i 0).2 hx
        simp [hα, hi] at this
    rw [this, β.hom.map_point]
    simp [hi]


theorem modF_map_apply {x y : LM} (α : x ⟶ y) (s : Fin x.n → ℤ) :
    modF.map α s = push α.toAss s := rfl

theorem col_of_fibre {x : LM} {c : LM.Color} (α : x ⟶ LM.ofColor c) (i₀ : Fin x.n)
    (hα : α.toAss.fibre (0 : Fin 1) = [i₀]) : x.col i₀ = c := by
  obtain ⟨k, hk⟩ := α.coloring (0 : Fin 1)
  rw [hα] at hk
  change [x.col i₀] = List.replicate k .a ++ if c = .m then [.m] else [] at hk
  cases c <;> rcases k with _ | _ | k <;> simp_all [List.replicate_succ]

theorem isStrongCocart_homMk {x : LM} (s : Fin x.n → ℤ) {c : LM.Color} (α : x ⟶ LM.ofColor c)
    (i₀ : Fin x.n) (hα : α.toAss.fibre (0 : Fin 1) = [i₀]) (t : Fin 1 → ℤ)
    (ht : modF.map α s = t) :
    IsStrongCocart PiF (CategoryOfElements.homMk (modF.elementsMk x s)
      (modF.elementsMk (LM.ofColor c) t) α ht) := by
  intro z g β hβ
  revert hβ
  change FinPointed.of 1 ⟶ FinPointed.of z.1.n at β
  intro hβ
  have hg : α.toAss.toFinPointed ≫ β = g.1.toAss.toFinPointed := hβ
  have hgf : ∀ k : Fin z.1.n, g.1.toAss.fibre k =
      if β.hom.toFun (some 0) = some k then [i₀] else [] :=
    fibre_of_comp α.toAss i₀ hα g.1.toAss β hg
  have hcol := col_of_fibre α i₀ hα
  have hH : ∀ k : Fin z.1.n, (assOfOne β).fibre k =
      if β.hom.toFun (some 0) = some k then [0] else [] := fun k => rfl
  let H : LM.ofColor c ⟶ z.1 := ⟨assOfOne β, fun k => by
    obtain ⟨K, hK⟩ := g.1.coloring k
    refine ⟨K, Eq.trans ?_ hK⟩
    change ((assOfOne β).fibre k).map (fun _ => c) = (g.1.toAss.fibre k).map x.col
    rw [hH, hgf]
    split_ifs <;> simp [hcol]⟩
  have hu : z.2 = push g.1.toAss s := g.2.symm
  have hts : t 0 = s i₀ := by
    rw [← ht, modF_map_apply]; simp [push, hα]
  refine ⟨CategoryOfElements.homMk _ _ H ?_, ⟨?_, rfl⟩, ?_⟩
  · change push (assOfOne β) t = z.2
    rw [hu]
    funext k
    simp only [push]
    rw [hH, hgf]
    split_ifs <;> simp [hts]
  · refine CategoryOfElements.ext _ _ _ (LM.Hom.ext (assHom_ext_fibre (funext fun k => ?_)))
    change ((assOfOne β).fibre k).flatMap α.toAss.fibre = g.1.toAss.fibre k
    rw [hH, hgf]
    split_ifs
    · change α.toAss.fibre (0 : Fin 1) ++ [] = [i₀]
      rw [List.append_nil, hα]
    · rfl
  · rintro h' ⟨-, hh'⟩
    refine CategoryOfElements.ext _ _ _ (LM.Hom.ext ?_)
    change h'.1.toAss = assOfOne β
    rw [eq_assOfOne h'.1.toAss]
    congr 1

def qZ : nerve Ob ⟶ lmNerve.{0} := nerveMap (CategoryOfElements.π modF) ≫ up (nerve LM)

theorem qZ_comp_lmProj : qZ ≫ lmProj.{0} = nerveMap PiF ≫ up (nerve FinPointed) := rfl

abbrev vx (x : LM) (s : Fin x.n → ℤ) : (nerve Ob) _⦋0⦌ := nerveEquiv.symm (modF.elementsMk x s)

theorem qZ_vx (x : LM) (s : Fin x.n → ℤ) : qZ.app _ (vx x s) = lmVertex x :=
  ULift.ext _ _ (ComposableArrows.ext₀ rfl)

theorem qZ_edgeMk {x y : Ob} (f : x ⟶ y) :
    qZ.app _ (nerve.edgeMk f).edge = lmEdge f.1 :=
  ULift.ext _ _ (nerveMap_app_mk₁ (CategoryOfElements.π modF) f)

theorem arrow_of_qZ {x y : Ob} (f : x ⟶ y) {x' y' : LM} (g : x' ⟶ y')
    (h : qZ.app _ (nerve.edgeMk f).edge = lmEdge g) : Arrow.mk f.1 = Arrow.mk g := by
  rw [qZ_edgeMk] at h
  exact congrArg ComposableArrows.arrowEquiv (congrArg ULift.down h)

abbrev edα {x y : LM} (α : x ⟶ y) (s : Fin x.n → ℤ) (t : Fin y.n → ℤ)
    (ht : push α.toAss s = t) : Edge (vx x s) (vx y t) :=
  nerve.edgeMk (CategoryOfElements.homMk (modF.elementsMk x s) (modF.elementsMk y t) α ht)

theorem inert_of_fibre {m : ℕ} (α : Ass.Hom m 1) (i₀ : Fin m) (hα : α.fibre 0 = [i₀]) :
    FinPointed.inert α.toFinPointed := fun j => by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨some i₀, (α.mem_fibre i₀ 0).1 (by simp [hα]), fun i hi => ?_⟩
  cases i with
  | none => exact absurd (α.toFinPointed.hom.map_point.symm.trans hi) (by simp)
  | some i =>
    have := (α.mem_fibre i 0).2 hi
    rw [hα, List.mem_singleton] at this
    rw [this]

theorem isInertOverLM_edα {x : LM} {c : LM.Color} (α : x ⟶ LM.ofColor c) (i₀ : Fin x.n)
    (hα : α.toAss.fibre (0 : Fin 1) = [i₀]) (s : Fin x.n → ℤ) (t : Fin 1 → ℤ)
    (ht : push α.toAss s = t) : IsInertOverLM qZ α (edα α s t ht).edge := by
  refine ⟨qZ_edgeMk _, inert_of_fibre α.toAss i₀ hα, ?_⟩
  rw [qZ_comp_lmProj]
  exact isCocartesianEdge_comp_up _ _
    (isCocartesianEdge_nerveMap PiF _ (isStrongCocart_homMk s α i₀ hα t ht))

theorem lm_hom_key (G : LM.tuple 1 ⟶ LM.tuple 1) (Φ : LM.ofColor .a ⟶ LM.ofColor .a)
    (h1 : G ≫ LM.inertA 0 = LM.inertA 0 ≫ Φ) (h2 : G ≫ LM.inertM = LM.inertM)
    (h3 : G ≫ LM.act 1 = LM.act 1) : Φ = 𝟙 _ := by
  have e2 := congrArg (fun f : LM.tuple 1 ⟶ LM.ofColor .m => f.toAss.fibre (0 : Fin 1)) h2
  have e3 := congrArg (fun f : LM.tuple 1 ⟶ LM.ofColor .m => f.toAss.fibre (0 : Fin 1)) h3
  have e1 := congrArg (fun f : LM.tuple 1 ⟶ LM.ofColor .a => f.toAss.fibre (0 : Fin 1)) h1
  change G.toAss.fibre 1 ++ [] = [1] at e2
  change G.toAss.fibre 0 ++ (G.toAss.fibre 1 ++ []) = [0, 1] at e3
  change G.toAss.fibre 0 ++ [] = (Φ.toAss.fibre (0 : Fin 1)).flatMap (fun _ => [(0 : Fin 2)]) at e1
  rw [List.append_nil] at e2
  rw [e2] at e3
  have hG0 : G.toAss.fibre 0 = [0] :=
    (List.append_left_inj [1]).1 (by rw [List.append_nil] at e3; exact e3)
  rw [hG0] at e1
  classical
  have hl := list_eq (Φ.toAss.nodup (0 : Fin 1)) (0 : Fin 1)
    ((0 : Fin 1) ∈ Φ.toAss.fibre (0 : Fin 1)) fun (i : Fin 1) => by
    rw [Subsingleton.elim i 0]; exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  refine LM.Hom.ext (assHom_ext_fibre (funext fun (j : Fin 1) => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [hl]
  split_ifs with h
  · rfl
  · rw [hl, if_neg h] at e1; simp at e1

theorem ob_hom_ext {x y : Ob} {f g : x ⟶ y} (h : f.1 = g.1) : f = g :=
  CategoryOfElements.ext _ _ _ h

theorem ho_ext {x y : Ob} {f g : hoObj (nerveEquiv.symm x) ⟶ hoObj (nerveEquiv.symm y)}
    (h : ((hoToCat Ob).map f).1 = ((hoToCat Ob).map g).1) : f = g :=
  (hoToCat Ob).map_injective (ob_hom_ext h)

theorem push_inertA (s : Fin 2 → ℤ) : push (LM.inertA 0).toAss s = fun _ => s 0 := by
  funext j; change ([(0 : Fin 2)].map s).sum = s 0; simp

theorem push_inertM (s : Fin 2 → ℤ) : push LM.inertM.toAss s = fun _ => s 1 := by
  funext j; change ([(1 : Fin 2)].map s).sum = s 1; simp

theorem push_act_one (s : Fin 2 → ℤ) : push (LM.act 1).toAss s = fun _ => s 0 + s 1 := by
  funext j
  change (((List.finRange 1).map Fin.castSucc ++ [Fin.last 1]).map s).sum = s 0 + s 1
  simp [List.finRange_succ]

theorem push_of_hom {x y : LM} {s : Fin x.n → ℤ} {t : Fin y.n → ℤ}
    (φ : modF.elementsMk x s ⟶ modF.elementsMk y t) {α : x ⟶ y} (h : φ.1 = α) :
    push α.toAss s = t :=
  h ▸ φ.2

theorem ob_tuple {y : Ob} {n : ℕ} (h : y.1 = LM.tuple n) :
    ∃ s : Fin (n + 1) → ℤ, y = modF.elementsMk (LM.tuple n) s := by
  rcases y with ⟨y1, ys⟩
  change y1 = _ at h
  subst h
  exact ⟨ys, rfl⟩

theorem ob_color {y : Ob} {c : LM.Color} (h : y.1 = LM.ofColor c) :
    ∃ s : Fin 1 → ℤ, y = modF.elementsMk (LM.ofColor c) s := by
  rcases y with ⟨y1, ys⟩
  change y1 = _ at h
  subst h
  exact ⟨ys, rfl⟩

def morObj (a b : ℤ) : MorphismObject qZ (vx (LM.ofColor .m) fun _ => a)
    (vx (LM.ofColor .m) fun _ => b) where
  obj := vx (LM.ofColor .a) fun _ => b - a
  obj_over := qZ_vx _ _
  pair := vx (LM.tuple 1) ![b - a, a]
  toObj := edα (LM.inertA 0) _ _ (push_inertA _)
  toM := edα LM.inertM _ _ (push_inertM _)
  inert := ⟨isInertOverLM_edα _ 0 rfl _ _ _, isInertOverLM_edα _ 1 rfl _ _ _⟩
  ev := edα (LM.act 1) _ _ ((push_act_one _).trans (by simp))
  ev_over := qZ_edgeMk _
  universal := by
    intro c y yc yM h hc hyc hyM hh
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective c
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective yc
    obtain ⟨ψ, rfl⟩ := nerve.edgeMk_surjective yM
    obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective h
    obtain ⟨hy1, hc1, hφ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ φ _ hyc.1)
    obtain ⟨_, _, hψ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ ψ _ hyM.1)
    obtain ⟨_, _, hχ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ χ _ hh)
    obtain ⟨ys, rfl⟩ := ob_tuple hy1
    obtain ⟨cs, rfl⟩ := ob_color hc1
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hφ hψ hχ
    have l1 := (push_inertA ys).symm.trans (push_of_hom φ hφ)
    have l2 := (push_inertM ys).symm.trans (push_of_hom ψ hψ)
    have l3 := (push_act_one ys).symm.trans (push_of_hom χ hχ)
    have e2 := congrFun l2 (0 : Fin 1)
    have e3 := congrFun l3 (0 : Fin 1)
    obtain rfl : ys = ![b - a, a] := by
      funext i; fin_cases i
      · simp only at e2 e3 ⊢; simp; omega
      · exact e2
    obtain rfl : cs = fun _ => b - a := l1.symm
    refine ⟨𝟙 _, ⟨𝟙 _, ?_, ?_, ?_⟩, ?_⟩
    · exact (Category.id_comp _).trans ((congrArg (fun k => hoHom (nerve.edgeMk k))
        (ob_hom_ext hφ.symm)).trans (Category.comp_id _).symm)
    · exact (Category.id_comp _).trans (congrArg (fun k => hoHom (nerve.edgeMk k))
        (ob_hom_ext hψ.symm))
    · exact (Category.id_comp _).trans (congrArg (fun k => hoHom (nerve.edgeMk k))
        (ob_hom_ext hχ.symm))
    · rintro f ⟨g, e1, e2, e3⟩
      refine ho_ext ?_
      have e1' := congrArg (fun k => ((hoToCat Ob).map k).1) e1
      have e2' := congrArg (fun k => ((hoToCat Ob).map k).1) e2
      have e3' := congrArg (fun k => ((hoToCat Ob).map k).1) e3
      simp only [Functor.map_comp, hoToCat_map] at e1' e2' e3'
      have k1 : ((hoToCat Ob).map g).1 ≫ LM.inertA 0 = LM.inertA 0 ≫ ((hoToCat Ob).map f).1 :=
        e1'.trans (congrArg (· ≫ ((hoToCat Ob).map f).1) hφ)
      have k2 : ((hoToCat Ob).map g).1 ≫ LM.inertM = LM.inertM := e2'.trans hψ
      have k3 : ((hoToCat Ob).map g).1 ≫ LM.act 1 = LM.act 1 := e3'.trans hχ
      exact (lm_hom_key _ _ k1 k2 k3).trans (congrArg Subtype.val
        ((hoToCat Ob).map_id (hoObj (vx (LM.ofColor .a) fun _ => b - a)))).symm

def sig : LM.tuple 2 ⟶ LM.tuple 1 :=
  ⟨⟨FinPointed.ofPartial fun i => some (if i = 0 then 0 else 1),
    fun j => if j = 0 then [0] else [1, 2], by decide, by decide⟩, fun j => by
      fin_cases j
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩⟩

theorem push_inertA_one (s : Fin 3 → ℤ) : push (LM.inertA 1).toAss s = fun _ => s 0 := by
  funext j; change ([(0 : Fin 3)].map s).sum = s 0; simp

theorem push_act_two (s : Fin 3 → ℤ) :
    push (LM.act 2).toAss s = fun _ => s 0 + s 1 + s 2 := by
  funext j
  change (((List.finRange 2).map Fin.castSucc ++ [Fin.last 2]).map s).sum = _
  simp [List.finRange_succ, add_assoc]

theorem push_sig (s : Fin 3 → ℤ) : push sig.toAss s = ![s 0, s 1 + s 2] := by
  funext j; fin_cases j
  · change ([(0 : Fin 3)].map s).sum = s 0; simp
  · change ([(1 : Fin 3), 2].map s).sum = s 1 + s 2; simp

theorem push_δ (δ : LM.tuple 2 ⟶ LM.tuple 1) (hδ0 : (LM.Hom.toAss δ).fibre 0 = [1])
    (hδ1 : (LM.Hom.toAss δ).fibre 1 = [2]) (s : Fin 3 → ℤ) :
    push δ.toAss s = ![s 1, s 2] := by
  funext j; fin_cases j
  · change ((δ.toAss.fibre 0).map s).sum = s 1; rw [hδ0]; simp
  · change ((δ.toAss.fibre 1).map s).sum = s 2; rw [hδ1]; simp

theorem lm_hom_key' (δ : LM.tuple 2 ⟶ LM.tuple 1) (hδ0 : (LM.Hom.toAss δ).fibre 0 = [1])
    (hδ1 : (LM.Hom.toAss δ).fibre 1 = [2]) (G : LM.tuple 2 ⟶ LM.tuple 1)
    (Φ : LM.tuple 1 ⟶ LM.ofColor .m) (h1 : G ≫ LM.inertA 0 = LM.inertA 1)
    (h2 : G ≫ LM.inertM = δ ≫ Φ) (h3 : G ≫ LM.act 1 = LM.act 2) : Φ = LM.act 1 := by
  have e1 := congrArg (fun f : LM.tuple 2 ⟶ LM.ofColor .a => f.toAss.fibre (0 : Fin 1)) h1
  have e2 := congrArg (fun f : LM.tuple 2 ⟶ LM.ofColor .m => f.toAss.fibre (0 : Fin 1)) h2
  have e3 := congrArg (fun f : LM.tuple 2 ⟶ LM.ofColor .m => f.toAss.fibre (0 : Fin 1)) h3
  change G.toAss.fibre 0 ++ [] = [0] at e1
  change G.toAss.fibre 1 ++ [] = (Φ.toAss.fibre (0 : Fin 1)).flatMap δ.toAss.fibre at e2
  change G.toAss.fibre 0 ++ (G.toAss.fibre 1 ++ []) = [0, 1, 2] at e3
  rw [List.append_nil] at e1 e2 e3
  rw [e1] at e3
  have hG1 : G.toAss.fibre 1 = [1, 2] := List.cons_injective e3
  rw [hG1] at e2
  have hnd := Φ.toAss.nodup (0 : Fin 1)
  have hΦ : Φ.toAss.fibre (0 : Fin 1) = [0, 1] := by
    generalize Φ.toAss.fibre (0 : Fin 1) = l at e2 hnd ⊢
    match l, e2, hnd with
    | [], e2, _ => simp at e2
    | [i], e2, _ => fin_cases i <;> simp [hδ0, hδ1] at e2
    | [i, j], e2, _ => fin_cases i <;> fin_cases j <;> simp [hδ0, hδ1] at e2 ⊢
    | i :: j :: k :: l, _, hnd =>
      exfalso
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hnd
  refine LM.Hom.ext (assHom_ext_fibre (funext fun (j : Fin 1) => ?_))
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [hΦ]
  decide

def expObj (c n : ℤ) : ExponentialObject qZ (vx (LM.ofColor .a) fun _ => c)
    (vx (LM.ofColor .m) fun _ => n) where
  obj := vx (LM.ofColor .m) fun _ => n - c
  obj_over := qZ_vx _ _
  pair := vx (LM.tuple 1) ![c, n - c]
  toC := edα (LM.inertA 0) _ _ (push_inertA _)
  toObj := edα LM.inertM _ _ (push_inertM _)
  inert := ⟨isInertOverLM_edα _ 0 rfl _ _ _, isInertOverLM_edα _ 1 rfl _ _ _⟩
  ev := edα (LM.act 1) _ _ ((push_act_one _).trans (by simp))
  ev_over := qZ_edgeMk _
  universal := by
    intro y t tc ty δ h hδ0 hδ1 hy htc hty hh
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨t, rfl⟩ := nerveEquiv.symm.surjective t
    obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective tc
    obtain ⟨ψ, rfl⟩ := nerve.edgeMk_surjective ty
    obtain ⟨χ, rfl⟩ := nerve.edgeMk_surjective h
    obtain ⟨ht1, _, hφ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ φ _ htc.1)
    obtain ⟨_, hy1, hψ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ ψ _ hty.1)
    obtain ⟨_, _, hχ⟩ := (Arrow.mk_eq_mk_iff _ _).1 (arrow_of_qZ χ _ hh)
    obtain ⟨ts, rfl⟩ := ob_tuple ht1
    obtain ⟨ys, rfl⟩ := ob_tuple hy1
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hφ hψ hχ
    have l1 := (push_inertA_one ts).symm.trans (push_of_hom φ hφ)
    have l2 := (push_δ δ hδ0 hδ1 ts).symm.trans (push_of_hom ψ hψ)
    have l3 := (push_act_two ts).symm.trans (push_of_hom χ hχ)
    have e1 : ts 0 = c := congrFun l1 (0 : Fin 1)
    have e3 : ts 0 + ts 1 + ts 2 = n := congrFun l3 (0 : Fin 1)
    obtain rfl : ys = ![ts 1, ts 2] := l2.symm
    have hΦ0 : push (LM.act 1).toAss ![ts 1, ts 2] = fun _ => n - c := by
      rw [push_act_one]; funext j; change ts 1 + ts 2 = n - c; omega
    have hG0 : push sig.toAss ts = ![c, n - c] := by
      rw [push_sig]; funext j; fin_cases j
      · exact e1
      · change ts 1 + ts 2 = n - c; omega
    refine ⟨hoHom (edα (LM.act 1) _ _ hΦ0), ⟨hoHom (edα sig _ _ hG0), ?_, ?_, ?_⟩, ?_⟩
    · refine ho_ext ?_
      rw [Functor.map_comp, hoToCat_map, hoToCat_map, hoToCat_map, hφ]
      exact LM.Hom.ext (assHom_ext_fibre (funext fun (j : Fin 1) => by
        obtain rfl : j = 0 := Subsingleton.elim _ _; rfl))
    · refine ho_ext ?_
      rw [Functor.map_comp, Functor.map_comp, hoToCat_map, hoToCat_map, hoToCat_map,
        hoToCat_map]
      change sig ≫ LM.inertM = ψ.1 ≫ LM.act 1
      rw [hψ]
      refine LM.Hom.ext (assHom_ext_fibre (funext fun (j : Fin 1) => ?_))
      obtain rfl : j = 0 := Subsingleton.elim _ _
      change [(1 : Fin 3), 2] ++ [] = δ.toAss.fibre 0 ++ (δ.toAss.fibre 1 ++ [])
      rw [hδ0, hδ1]; rfl
    · refine ho_ext ?_
      rw [Functor.map_comp, hoToCat_map, hoToCat_map, hoToCat_map, hχ]
      exact LM.Hom.ext (assHom_ext_fibre (funext fun (j : Fin 1) => by
        obtain rfl : j = 0 := Subsingleton.elim _ _; rfl))
    · rintro f ⟨g, e1, e2, e3⟩
      refine ho_ext ?_
      have e1' := congrArg (fun k => ((hoToCat Ob).map k).1) e1
      have e2' := congrArg (fun k => ((hoToCat Ob).map k).1) e2
      have e3' := congrArg (fun k => ((hoToCat Ob).map k).1) e3
      simp only [Functor.map_comp, hoToCat_map] at e1' e2' e3'
      have k1 : ((hoToCat Ob).map g).1 ≫ LM.inertA 0 = LM.inertA 1 := e1'.trans hφ
      have k2 : ((hoToCat Ob).map g).1 ≫ LM.inertM = δ ≫ ((hoToCat Ob).map f).1 :=
        e2'.trans (congrArg (· ≫ ((hoToCat Ob).map f).1) hψ)
      have k3 : ((hoToCat Ob).map g).1 ≫ LM.act 1 = LM.act 2 := e3'.trans hχ
      rw [hoToCat_map]
      exact lm_hom_key' δ hδ0 hδ1 _ _ k1 k2 k3

def morObj25 : MorphismObject qZ (vx (LM.ofColor .m) fun _ => 2) (vx (LM.ofColor .m) fun _ => 5) :=
  morObj 2 5

def expObj25 :
    ExponentialObject qZ (vx (LM.ofColor .a) fun _ => 2) (vx (LM.ofColor .m) fun _ => 5) :=
  expObj 2 5

end Morphism

section Functors

section Elements
variable {C : Type} [Category.{0} C] {F : C ⥤ Type}

theorem eqToHom_val' {e e' : F.Elements} (h : e = e') :
    (eqToHom h).1 = eqToHom (congrArg Sigma.fst h) := by
  subst h; rfl

theorem elem_eq {e₀ e e' : F.Elements} (f : e₀ ⟶ e) (g : e₀ ⟶ e') (h : e.1 = e'.1)
    (hfg : f.1 ≫ eqToHom h = g.1) : e = e' := by
  obtain ⟨c, x⟩ := e
  obtain ⟨c', x'⟩ := e'
  obtain rfl : c = c' := h
  simp only [eqToHom_refl, Category.comp_id] at hfg
  have h1 := f.2
  have h2 := g.2
  rw [hfg] at h1
  exact Functor.Elements.ext _ _ rfl (by simpa using h1.symm.trans h2)

theorem eqToHom_sandwich {a b c d : C} (x : b ⟶ c) (p : a = b) (q : c = d) (r : d = c)
    (p' : a = b) : (eqToHom p ≫ x ≫ eqToHom q) ≫ eqToHom r = eqToHom p' ≫ x := by
  subst p q; simp

theorem simplex_eq {k : ℕ} (L L' : ComposableArrows F.Elements k)
    (hπ : L ⋙ CategoryOfElements.π F = L' ⋙ CategoryOfElements.π F)
    (h0 : L.obj 0 = L'.obj 0) : L = L' := by
  have hobj : ∀ i, L.obj i = L'.obj i := fun i =>
    elem_eq (L.map (homOfLE (Fin.zero_le i))) (eqToHom h0 ≫ L'.map (homOfLE (Fin.zero_le i)))
      (Functor.congr_obj hπ i) (by
        have := Functor.congr_hom hπ (homOfLE (Fin.zero_le i))
        simp only [Functor.comp_map] at this
        change (L.map _).1 = _ at this
        rw [this, CategoryOfElements.comp_val, eqToHom_val']
        exact eqToHom_sandwich _ _ _ _ _)
  refine CategoryTheory.Functor.ext hobj fun i j φ => (CategoryOfElements.π F).map_injective ?_
  have := Functor.congr_hom hπ φ
  simp only [Functor.comp_map] at this
  rw [this, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]

end Elements

abbrev constZ : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj ℤ

def constSimplex (e : Ob) (k : SimplexCategoryᵒᵖ) : (nerve Ob).obj k := (Functor.const _).obj e

abbrev fibZ (c : LM.Color) : SSet.{0} := fiber qZ (lmVertex (LM.ofColor c))

theorem fibZ_obj_zero {c : LM.Color} (k : SimplexCategoryᵒᵖ) (u : (fibZ c).obj k) :
    (((pullback.fst _ _ : fibZ c ⟶ _).app k u).obj 0).1 = LM.ofColor c :=
  Functor.congr_obj (congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := qZ)
    (g := const (X := Δ[0]) (lmVertex (LM.ofColor c))))) 0

def labOf (e : Ob) {c : LM.Color} (h : e.1 = LM.ofColor c) : ℤ :=
  e.2 (Fin.cast (congrArg LM.n h).symm (0 : Fin 1))

theorem eq_labOf (e : Ob) {c : LM.Color} (h : e.1 = LM.ofColor c) :
    e = modF.elementsMk (LM.ofColor c) fun _ => labOf e h := by
  obtain ⟨x, s⟩ := e
  change x = _ at h
  subst h
  have : s = fun _ => s (0 : Fin 1) := funext fun (j : Fin 1) => by rw [Subsingleton.elim j 0]
  exact congrArg (modF.elementsMk (LM.ofColor c)) this

def labFun {c : LM.Color} (k : SimplexCategoryᵒᵖ) (u : (fibZ c).obj k) : ℤ :=
  labOf _ (fibZ_obj_zero k u)

theorem fibZ_fst {c : LM.Color} (k : SimplexCategoryᵒᵖ) (u : (fibZ c).obj k) :
    (pullback.fst _ _ : fibZ c ⟶ _).app k u =
      constSimplex (modF.elementsMk (LM.ofColor c) fun _ => labFun k u) k := by
  have hc := congrArg (fun φ => (φ.app k u).down) (pullback.condition (f := qZ)
    (g := const (X := Δ[0]) (lmVertex (LM.ofColor c))))
  apply simplex_eq
  · exact hc
  · exact eq_labOf _ _

def labFib (c : LM.Color) : fibZ c ⟶ constZ where
  app k := TypeCat.ofHom (labFun k)
  naturality k k' θ := by
    ext u
    change labFun k' ((fibZ c).map θ u) = labFun k u
    have h1 := fibZ_fst k' ((fibZ c).map θ u)
    rw [NatTrans.naturality_apply, fibZ_fst k u] at h1
    have h2 : (modF.elementsMk (LM.ofColor c) fun _ => labFun k' ((fibZ c).map θ u)) =
        modF.elementsMk (LM.ofColor c) fun _ => labFun k u :=
      (congrArg (fun x : (nerve Ob).obj k' => x.obj 0) h1).symm
    exact congrFun (eq_of_heq (Sigma.mk.inj h2).2) (0 : Fin 1)

def opConst : constZ.op ⟶ constZ where
  app _ := TypeCat.ofHom fun x => opObjEquiv x

def subZ : constZ ⊗ constZ ⟶ constZ where
  app _ := TypeCat.ofHom fun (p : ℤ × ℤ) => p.2 - p.1

def embZ (c : LM.Color) : constZ ⟶ nerve Ob where
  app k := TypeCat.ofHom fun z => constSimplex (modF.elementsMk (LM.ofColor c) fun _ => z) k

theorem embZ_qZ (c : LM.Color) (X : SSet.{0}) (f : X ⟶ constZ) :
    (f ≫ embZ c) ≫ qZ = const (stdSimplex.obj₀Equiv.symm 0) ≫
      const (X := Δ[0]) (lmVertex (LM.ofColor c)) := by
  rw [comp_const]
  ext k x
  rfl

def toFib (c : LM.Color) {X : SSet.{0}} (f : X ⟶ constZ) : X ⟶ fibZ c :=
  pullback.lift (f ≫ embZ c) (const (stdSimplex.obj₀Equiv.symm 0)) (embZ_qZ c X f)

theorem toFib_fst (c : LM.Color) {X : SSet.{0}} (f : X ⟶ constZ) (x : X _⦋0⦌) :
    (pullback.fst _ _ : fibZ c ⟶ _).app _ ((toFib c f).app _ x) =
      vx (LM.ofColor c) fun _ => f.app _ x := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, toFib, pullback.lift_fst]
  exact ComposableArrows.ext₀ rfl

theorem fibZ_vertex {c : LM.Color} (u : (fibZ c) _⦋0⦌) :
    (pullback.fst _ _ : fibZ c ⟶ _).app _ u = vx (LM.ofColor c) fun _ => (labFib c).app _ u :=
  (fibZ_fst _ u).trans (ComposableArrows.ext₀ rfl)

def diffZ {X Y : SSet.{0}} (f : X ⟶ constZ) (g : Y ⟶ constZ) : X.op ⊗ Y ⟶ constZ :=
  lift (fst _ _ ≫ opFunctor.map f ≫ opConst) (snd _ _ ≫ g) ≫ subZ

def morFunctorZ : MorphismObjectFunctor qZ where
  mor := toFib .a (diffZ (labFib .m) (labFib .m))
  isMorphismObject M N := by
    rw [fibZ_vertex M, fibZ_vertex N]
    exact ⟨morObj _ _, (toFib_fst .a (diffZ (labFib .m) (labFib .m))
      ((opObjEquiv.symm M, N) : ((fibZ .m).op ⊗ fibZ .m) _⦋0⦌)).symm⟩

def expFunctorZ : ExponentialFunctor qZ where
  exp := toFib .m (diffZ (labFib .a) (labFib .m))
  isExponentialObject c N := by
    rw [fibZ_vertex c, fibZ_vertex N]
    exact ⟨expObj _ _, (toFib_fst .m (diffZ (labFib .a) (labFib .m))
      ((opObjEquiv.symm c, N) : ((fibZ .a).op ⊗ fibZ .m) _⦋0⦌)).symm⟩

end Functors

section NerveExt
variable {D : Type} [Category.{0} D]

theorem nerve_hom_ext {X : SSet.{0}} {f g : X ⟶ nerve D}
    (h : ∀ e : X _⦋1⦌, f.app _ e = g.app _ e) : f = g := by
  have h0 : ∀ v : X _⦋0⦌, f.app _ v = g.app _ v := fun v => by
    have := congrArg ((nerve D).δ 0) (h (X.σ 0 v))
    simp only [SimplicialObject.δ] at this
    rwa [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← SimplicialObject.δ,
      show (0 : Fin 2) = Fin.castSucc 0 from rfl, SSet.δ_comp_σ_self_apply] at this
  ext ⟨m⟩ x
  induction m using SimplexCategory.rec with | _ m => ?_
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    exact Path.ext₀ (congrArg (fun y => ((Nerve.strictSegal D).spineEquiv 0 y).vertex 0) (h0 x))
  | succ m =>
    refine Path.ext' fun i => ?_
    change (nerve D).map _ (f.app _ x) = (nerve D).map _ (g.app _ x)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact h _

theorem nerve_simplex_ext {m : ℕ} {f g : Δ[m] ⟶ nerve D} (S : (Δ[m] : SSet.{0}).Subcomplex)
    (hS : ∀ i : Fin m, stdSimplex.objMk (SimplexCategory.mkOfSucc i).toOrderHom ∈ S.obj _)
    (hS0 : stdSimplex.obj₀Equiv.symm 0 ∈ S.obj (op ⦋0⦌)) (h : S.ι ≫ f = S.ι ≫ g) : f = g := by
  have key : ∀ {d : ℕ} (t : Δ[m] _⦋d⦌), t ∈ S.obj _ → f.app _ t = g.app _ t := fun t ht =>
    congrArg (fun φ => φ.app _ ⟨t, ht⟩) h
  apply SSet.yonedaEquiv.injective
  apply (Nerve.strictSegal D).spineInjective
  cases m with
  | zero =>
    refine Path.ext₀ ?_
    show (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f.app _ (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      (nerve D).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (g.app _ (SSet.yonedaEquiv (𝟙 Δ[0])))
    refine congrArg _ (key _ ?_)
    convert hS0 using 1
    exact stdSimplex.obj₀Equiv.injective (Fin.ext (by simp))
  | succ m =>
    refine Path.ext' fun i => ?_
    show (nerve D).map (SimplexCategory.mkOfSucc i).op (f.app _ (SSet.yonedaEquiv (𝟙 _))) =
      (nerve D).map (SimplexCategory.mkOfSucc i).op (g.app _ (SSet.yonedaEquiv (𝟙 _)))
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact key _ (hS i)

end NerveExt
section Degenerate

def lm0 : LM := ⟨0, Fin.elim0⟩

theorem finPointed_zero_hom_eq (f g : FinPointed.of 0 ⟶ FinPointed.of 0) : f = g := by
  ext x
  rcases x with _ | i
  · change f.hom.toFun none = _ ↔ g.hom.toFun none = _
    rw [show f.hom.toFun none = none from f.hom.map_point,
      show g.hom.toFun none = none from g.hom.map_point]
  · exact i.elim0

theorem lm0_hom_eq (f g : lm0 ⟶ lm0) : f = g :=
  LM.Hom.ext (Ass.Hom.ext (finPointed_zero_hom_eq _ _) (funext fun j => j.elim0))

theorem nerve_edge_eq_id {D : Type} [Category.{0} D] {d : D} (hd : ∀ f g : d ⟶ d, f = g)
    (E : (nerve D).Edge (nerveEquiv.symm d) (nerveEquiv.symm d)) :
    E.edge = (nerve D).σ 0 (nerveEquiv.symm d) := by
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective E
  rw [hd f (𝟙 d), nerve.edgeMk_id]
  rfl

theorem nerve_eq_const {D : Type} [Category.{0} D] {X : SSet.{0}} (τ : X ⟶ nerve D) (d : D)
    (hd : ∀ f g : d ⟶ d, f = g) (h : ∀ v : X _⦋0⦌, τ.app _ v = nerveEquiv.symm d) :
    τ = SSet.const (nerveEquiv.symm d) := by
  apply nerve_hom_ext
  intro e
  have h1 : (nerve D).δ 1 (τ.app _ e) = nerveEquiv.symm d := by
    rw [← h (X.δ 1 e)]; simp only [SimplicialObject.δ]; rw [NatTrans.naturality_apply]
  have h0 : (nerve D).δ 0 (τ.app _ e) = nerveEquiv.symm d := by
    rw [← h (X.δ 0 e)]; simp only [SimplicialObject.δ]; rw [NatTrans.naturality_apply]
  refine (nerve_edge_eq_id hd (Edge.mk (τ.app _ e) h1 h0)).trans ?_
  rfl

theorem vertex_mem_horn {n : ℕ} (i j : Fin (n + 3)) :
    stdSimplex.obj₀Equiv.symm j ∈ (horn.{0} (n + 2) i).obj (op ⦋0⦌) := by
  rw [mem_horn_iff_notMem_range]
  have : ∃ k : Fin (n + 3), k ≠ i ∧ k ≠ j := by
    by_contra hne
    push Not at hne
    have h0 := hne ⟨0, by omega⟩
    have h1 := hne ⟨1, by omega⟩
    have h2 := hne ⟨2, by omega⟩
    simp only [ne_eq, Fin.ext_iff] at h0 h1 h2
    omega
  obtain ⟨k, hki, hkj⟩ := this
  refine ⟨k, hki, fun ⟨a, ha⟩ => hkj ?_⟩
  rw [← ha]; rfl

theorem vertex_mem_boundary {k : ℕ} (j : Fin (k + 2)) :
    stdSimplex.obj₀Equiv.symm j ∈ (boundary.{0} (k + 1)).obj (op ⦋0⦌) := by
  rw [mem_boundary_iff_notMem_range]
  refine ⟨if j = 0 then 1 else 0, fun ⟨a, ha⟩ => ?_⟩
  have : (if j = 0 then (1 : Fin (k + 2)) else 0) = j := by rw [← ha]; rfl
  split_ifs at this with h
  · exact absurd (this.trans h) (by simp)
  · exact h this.symm

theorem hasLift_pt {D : Type} [Category.{0} D] {d : D} (hd : ∀ f g : d ⟶ d, f = g) {m : ℕ}
    (S : (Δ[m] : SSet.{0}).Subcomplex)
    (hS : ∀ j, stdSimplex.obj₀Equiv.symm j ∈ S.obj (op ⦋0⦌)) {q : Δ[0] ⟶ uliftFunctor.obj (nerve D)}
    (hq : q = SSet.const (ULift.up (nerveEquiv.symm d)))
    {σ : (S : SSet.{0}) ⟶ Δ[0]} {τ : Δ[m] ⟶ uliftFunctor.obj (nerve D)}
    (sq : CommSq σ S.ι q τ) : sq.HasLift := by
  have hτ : τ ≫ down _ = SSet.const (nerveEquiv.symm d) := by
    refine nerve_eq_const _ d hd fun v => ?_
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    have := congrArg (fun φ => (φ ≫ down _).app _
      (⟨stdSimplex.obj₀Equiv.symm j, hS j⟩ : (S : SSet.{0}) _⦋0⦌)) sq.w
    simp only [hq] at this
    exact this.symm
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk (stdSimplex.isTerminalObj₀.from _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
  subst hq
  have : τ = τ ≫ down _ ≫ up _ := by rw [down_up, Category.comp_id]
  rw [this, ← Category.assoc, hτ]
  rfl

theorem isCategoricalEquivalence_id' (X : SSet.{0}) : IsCategoricalEquivalence (𝟙 X) := by
  intro A
  rw [show A.hoEHomMap (𝟙 X) = 𝟭 _ by
    simp only [hoEHomMap, eHomWhiskerLeft_id, CategoryTheory.Functor.map_id,
      Cat.Hom.id_toFunctor]]
  infer_instance

theorem isCocartesianEdge_down_comp {X Y : SSet.{0}} (p : X ⟶ Y) (e : (uliftFunctor.obj X) _⦋1⦌)
    (h : IsCocartesianEdge p ((down X).app _ e)) : IsCocartesianEdge (down X ≫ p) e := by
  intro n σ τ he sq
  obtain ⟨⟨l⟩⟩ := h n (σ ≫ down X) τ (by
    change (down X).app _ (σ.app _ _) = _
    rw [he]) ⟨by simpa only [Category.assoc] using sq.w⟩
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk (l.l ≫ up X) ?_ ?_)
  · rw [← Category.assoc, l.fac_left, Category.assoc, down_up, Category.comp_id]
  · rw [Category.assoc, ← Category.assoc (up X), up_down, Category.id_comp, l.fac_right]

theorem isStrongCocart_id {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) (x : D) :
    IsStrongCocart P (𝟙 x) := by
  intro z g β hβ
  rw [P.map_id, Category.id_comp] at hβ
  exact ⟨g, ⟨Category.id_comp _, hβ.symm⟩, fun h hh => by simpa using hh.1⟩

theorem lm_n_eq_zero {y z : LM} (hz : z.n = 0) (f : z ⟶ y) (g : y ⟶ z) (h : g ≫ f = 𝟙 y) :
    y.n = 0 := by
  by_contra hy
  have := congrArg (fun φ : y ⟶ y => φ.toAss.fibre ⟨0, by omega⟩) h
  change ((f.toAss.fibre _).flatMap g.toAss.fibre) = [_] at this
  have hnil : f.toAss.fibre ⟨0, by omega⟩ = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun i _ => (i.cast hz).elim0
  rw [hnil] at this
  simp at this

theorem lm0_eq {y : LM} (hy : y.n = 0) : y = lm0 := by
  obtain ⟨n, col⟩ := y
  subst hy
  simp only [lm0, LM.mk.injEq, heq_eq_eq, true_and]
  funext i
  exact i.elim0

theorem eq_of_isInvertibleEdge_lm0 (e : lmNerve.{0} _⦋1⦌) (h1 : lmNerve.δ 1 e = lmVertex lm0)
    (hinv : lmNerve.IsInvertibleEdge e) : e = lmNerve.σ 0 (lmVertex lm0) := by
  obtain ⟨I⟩ := hinv
  let I' := I.map (down (nerve LM))
  have hc := (nerve.homEquiv_comp I'.invHomId).trans (nerve.homEquiv_id _)
  have ha : (down (nerve LM)).app _ (lmNerve.δ 1 e) = nerveEquiv.symm lm0 := by rw [h1]; rfl
  have hz : (nerveEquiv ((down (nerve LM)).app _ (lmNerve.δ 1 e))).n = 0 := by rw [ha]; rfl
  have hy := lm_n_eq_zero hz _ _ hc
  have hb : (down (nerve LM)).app _ (lmNerve.δ 0 e) = nerveEquiv.symm lm0 := by
    rw [← lm0_eq hy]; exact (nerveEquiv.symm_apply_apply _).symm
  have := nerve_edge_eq_id lm0_hom_eq (Edge.mk ((down (nerve LM)).app _ e) ha hb)
  exact congrArg ULift.up this

def q0 : Δ[0] ⟶ lmNerve.{0} := SSet.const (lmVertex lm0)

theorem q0_comp : q0 ≫ lmProj.{0} = SSet.const (ULift.up (nerveEquiv.symm (FinPointed.of 0))) := by
  rw [q0, SSet.const_comp]
  congr 1

theorem isIsofibration_q0 : IsIsofibration q0 := by
  refine ⟨?_, fun x e he hinv => ?_⟩
  · rintro _ _ _ ⟨i, -, -⟩
    exact ⟨fun sq => hasLift_pt lm0_hom_eq _ (vertex_mem_horn i) rfl sq⟩
  · have h1 : lmNerve.δ 1 e = lmVertex lm0 := he
    refine ⟨(Edge.id x).edge, (Edge.id x).src_eq, ?_, ⟨(Edge.InvStruct.invStructId x).ofEq rfl⟩⟩
    rw [eq_of_isInvertibleEdge_lm0 e h1 hinv]
    rfl

theorem obj_eq_of_vertex {a b : ℕ} (h : finStarVertex.{0} a = finStarVertex.{0} b) : a = b :=
  congrArg (fun v : finPointedNerve.{0} _⦋0⦌ => (show ℕ from v.down.obj 0)) h

theorem isInfinityOperad_q0 : IsInfinityOperad (q0 ≫ lmProj.{0}) := by
  have hP := q0_comp
  have hv : ∀ x, (q0 ≫ lmProj.{0}).app _ x = finStarVertex 0 := fun x => by rw [hP]; rfl
  refine ⟨?_, fun x g hg hx => ?_, fun n x e hx _ => ?_, fun n c hc => ?_⟩
  · rintro _ _ _ ⟨i, -, -⟩
    exact ⟨fun sq => hasLift_pt finPointed_zero_hom_eq _ (vertex_mem_horn i) hP sq⟩
  · refine ⟨(Edge.id x).edge, (Edge.id x).src_eq, ?_, fun n σ τ _ sq =>
      hasLift_pt finPointed_zero_hom_eq _ (vertex_mem_horn 0) hP sq⟩
    rw [hv x] at hx
    have h0 : (show ℕ from g.down.obj 0) = 0 := congrArg (fun v : finPointedNerve.{0} _⦋0⦌ =>
      (show ℕ from v.down.obj 0)) hx
    have h1 : (show ℕ from g.down.obj 1) = 0 := by
      by_contra hne
      obtain ⟨i, hi, -⟩ := hg ⟨0, Nat.pos_of_ne_zero hne⟩
      rcases i with _ | i
      · exact absurd (g.down.hom.hom.map_point.symm.trans hi) (by simp)
      · exact (i.cast h0).elim0
    have hb : finPointedNerve.δ 0 g = finStarVertex 0 :=
      ULift.ext _ _ (ComposableArrows.ext₀ h1)
    have := nerve_edge_eq_id finPointed_zero_hom_eq
      (Edge.mk (X := nerve FinPointed) g.down (congrArg ULift.down hx)
        (congrArg ULift.down hb))
    rw [hP]
    exact (congrArg ULift.up this).symm
  · rw [hv x] at hx
    obtain rfl := obj_eq_of_vertex hx
    intro k ω₀ σ τ₀ τ _ _ _ h0 _ _
    obtain ⟨⟨l⟩⟩ := hasLift_pt finPointed_zero_hom_eq _ vertex_mem_boundary hP
      (⟨h0.symm⟩ : CommSq ω₀ (boundary (k + 1)).ι _ τ₀)
    exact ⟨l.l, l.fac_left, l.fac_right, fun i => i.elim0⟩
  · cases n with
    | zero =>
      exact ⟨stdSimplex.obj₀Equiv.symm 0, Fin.elim0, hv _, fun i => i.elim0⟩
    | succ n =>
      have := obj_eq_of_vertex ((hv (c 0)).symm.trans (hc 0))
      omega

theorem isFibrationOfOperads_q0 : IsFibrationOfOperads lmProj.{0} q0 := by
  refine ⟨isIsofibration_q0, isInfinityOperad_q0, fun e he => ⟨he.1, ?_⟩,
    inferInstanceAs (Quasicategory ((SSet.uliftFunctor.{0, 0}).obj (nerve LM)))⟩
  change IsCocartesianEdge (down (nerve LM) ≫ nerveMap (LM.toAss ⋙ Ass.toFinPointed) ≫
    up (nerve FinPointed)) _
  refine isCocartesianEdge_down_comp _ _ (isCocartesianEdge_comp_up _ _ ?_)
  have hd : (down (nerve LM)).app _ (q0.app _ e) =
      (ComposableArrows.mk₁ (𝟙 lm0) : (nerve LM) _⦋1⦌) := by
    have h1 := nerve_edge_eq_id lm0_hom_eq
      (Edge.mk (X := nerve LM) ((down (nerve LM)).app _ (q0.app _ e)) rfl rfl)
    have h2 := nerve_edge_eq_id lm0_hom_eq (nerve.edgeMk (𝟙 lm0))
    exact h1.trans h2.symm
  rw [hd]
  exact isCocartesianEdge_nerveMap _ _ (isStrongCocart_id _ _)

def weakEnrichmentEmpty : WeakEnrichment (lmAlgebraProj q0) (lmModuleFiber q0) where
  total := Δ[0]
  q := q0
  isFibration := isFibrationOfOperads_q0
  toAlgebra := 𝟙 _
  toAlgebra_comm := Category.id_comp _
  isEquivalence_toAlgebra := isCategoricalEquivalence_id' _
  toModule := 𝟙 _
  isEquivalence_toModule := isCategoricalEquivalence_id' _

end Degenerate

section Inner

theorem spine_mem_horn {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (j : Fin (n + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfSucc j).toOrderHom ∈ (horn.{0} (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have hr : ∀ k, k ∈ Set.range (stdSimplex.objMk.{0} (SimplexCategory.mkOfSucc j).toOrderHom) →
      k = j.castSucc ∨ k = j.succ := by
    rintro k ⟨a, rfl⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl
  by_contra hne
  push Not at hne
  have hk : ∀ k : Fin (n + 3), k ≠ i → (k : ℕ) = j ∨ (k : ℕ) = j + 1 := fun k hk => by
    rcases hr k (hne k hk) with h | h <;> simp [h]
  have hi0 : (0 : ℕ) < i := h0
  have hin : (i : ℕ) < n + 2 := hn
  rcases Nat.lt_or_ge (n + 3) 4 with h | h
  · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
    simp at a b; omega
  · by_cases hi1 : (i : ℕ) = 1
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨3, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega
    · have a := hk ⟨0, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have b := hk ⟨1, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      have c := hk ⟨n + 2, by omega⟩ (fun h => by simp [Fin.ext_iff] at h; omega)
      simp at a b c; omega

theorem innerFibrations_nerveMap {D E : Type} [Category.{0} D] [Category.{0} E] (F : D ⥤ E) :
    innerFibrations (nerveMap F ≫ up (nerve E)) := by
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨σ', hσ'⟩ := Quasicategory.hornFilling h0 hn σ
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk σ' hσ'.symm ?_)
  have : σ' ≫ nerveMap F = τ ≫ down _ := by
    refine nerve_simplex_ext _ (spine_mem_horn h0 hn) (vertex_mem_horn i 0) ?_
    rw [← Category.assoc, ← hσ', ← Category.assoc, ← sq.w, Category.assoc, Category.assoc,
      up_down, Category.comp_id]
  rw [← Category.assoc, this, Category.assoc, down_up, Category.comp_id]

theorem innerFibrations_qZ : innerFibrations qZ :=
  innerFibrations_nerveMap (CategoryOfElements.π modF)

theorem innerFibrations_qZ_comp : innerFibrations (qZ ≫ lmProj.{0}) := by
  rw [qZ_comp_lmProj]
  exact innerFibrations_nerveMap PiF

end Inner



section Sub
variable {D : Type} [Category.{0} D] {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex}
  (φ : (S : SSet.{0}) ⟶ nerve D)

def ss {e : ℕ} (g : ⦋e⦌ ⟶ ⦋d⦌) (h : stdSimplex.objMk g.toOrderHom ∈ S.obj (op ⦋e⦌)) :
    (S : SSet.{0}) _⦋e⦌ := ⟨_, h⟩

def sAr {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k') : Arrow D :=
  Arrow.mk ((φ.app _ t).map (homOfLE h))

theorem sAr_eq_of {e e' : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (t' : (S : SSet.{0}) _⦋e'⦌)
    (k k' : Fin (e + 1)) (h : k ≤ k') (l l' : Fin (e' + 1)) (h' : l ≤ l')
    (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') : sAr φ t k k' h = sAr φ t' l l' h' := by
  have hm : ∀ {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k'),
      sAr φ ((S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t) 0 1 (Fin.zero_le _) =
        sAr φ t k k' h := fun t k k' h => by
    unfold sAr; rw [NatTrans.naturality_apply]; rfl
  have he : (S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (S : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [← hm t, ← hm t', he]

variable (hV : ∀ a : Fin (d + 1),
  stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋d⦌ a).toOrderHom ∈ S.obj (op ⦋0⦌))

def sV (a : Fin (d + 1)) : D := (φ.app _ (ss _ (hV a))).obj 0

theorem sObj_eq {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k : Fin (e + 1)) :
    (φ.app _ t).obj k = sV φ hV (t.1 k) :=
  congrArg Arrow.left (sAr_eq_of φ t (ss _ (hV (t.1 k))) k k le_rfl 0 0 le_rfl rfl rfl)

def sA (a b : Fin (d + 1)) (hab : a ≤ b)
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sV φ hV a ⟶ sV φ hV b :=
  eqToHom (sObj_eq φ hV (ss _ hm) 0).symm ≫ (φ.app _ (ss _ hm)).map (homOfLE (Fin.zero_le 1)) ≫
    eqToHom (sObj_eq φ hV (ss _ hm) 1)

theorem sAr_eq_A {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k')
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe (t.1 k) (t.1 k')
      (stdSimplex.monotone_apply t.1 h)).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sAr φ t k k' h = Arrow.mk (sA φ hV (t.1 k) (t.1 k') _ hm) :=
  (sAr_eq_of φ t (ss _ hm) k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem sA_self (a : Fin (d + 1))
    (hm : stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈ S.obj (op ⦋1⦌)) :
    sA φ hV a a le_rfl hm = 𝟙 _ :=
  arrow_eq ((sAr_eq_A φ hV (ss _ (hV a)) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((φ.app _ (ss _ (hV a))).map_id 0)))

theorem sA_comp (a b c : Fin (d + 1)) (hab : a ≤ b) (hbc : b ≤ c)
    (hT : stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
      S.obj (op ⦋2⦌)) (h₁ h₂ h₃) :
    sA φ hV a b hab h₁ ≫ sA φ hV b c hbc h₂ = sA φ hV a c (hab.trans hbc) h₃ := by
  let T := ss _ hT
  have h01 := sAr_eq_A φ hV T 0 1 (by decide) h₁
  have h12 := sAr_eq_A φ hV T 1 2 (by decide) h₂
  have h02 := sAr_eq_A φ hV T 0 2 (by decide) h₃
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ h01.symm h12.symm).trans
    (((congrArg Arrow.mk ((φ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans h02)

theorem sA_congr {a a' b b' : Fin (d + 1)} (ha : a = a') (hb : b = b') (hab hm hab' hm') :
    Arrow.mk (sA φ hV a b hab hm) = Arrow.mk (sA φ hV a' b' hab' hm') := by
  subst ha hb; rfl

theorem mem_face {e : ℕ} (t : (S : SSet.{0}) _⦋e⦌) (k k' : Fin (e + 1)) (h : k ≤ k') :
    stdSimplex.objMk (SimplexCategory.mkOfLe (t.1 k) (t.1 k')
      (stdSimplex.monotone_apply t.1 h)).toOrderHom ∈ S.obj (op ⦋1⦌) := by
  convert ((S : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t).2 using 1
  exact DFunLike.ext _ _ fun i => by fin_cases i <;> rfl

end Sub

section Realize
variable {D E : Type} [Category.{0} D] [Category.{0} E]

theorem composable_ext {m : ℕ} {F G : ComposableArrows D m}
    (h : ∀ a b (hab : a ≤ b), Arrow.mk (F.map (homOfLE hab)) = Arrow.mk (G.map (homOfLE hab))) :
    F = G :=
  CategoryTheory.Functor.ext (fun a => congrArg Arrow.left (h a a le_rfl)) fun a b φ => by
    obtain ⟨_, _, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h a b (leOfHom φ))
    exact h'

theorem arrow_idx {m : ℕ} (F : ComposableArrows D m) {a a' b b' : Fin (m + 1)} (ha : a = a')
    (hb : b = b') (h : a ≤ b) (h' : a' ≤ b') :
    Arrow.mk (F.map (homOfLE h)) = Arrow.mk (F.map (homOfLE h')) := by
  subst ha hb; rfl

theorem arrow_comp_eqToHom {X Y Y' : D} (f : X ⟶ Y) (q : Y = Y') :
    Arrow.mk (f ≫ eqToHom q) = Arrow.mk f := by
  subst q; simp

theorem realize {d : ℕ} {S : (Δ[d] : SSet.{0}).Subcomplex} (φ : (S : SSet.{0}) ⟶ nerve D) (hV)
    (F : ComposableArrows D d)
    (hF : ∀ a b hab hm, Arrow.mk (F.map (homOfLE hab)) = Arrow.mk (sA φ hV a b hab hm)) :
    S.ι ≫ SSet.yonedaEquiv.symm F = φ := by
  ext m t
  induction m using Opposite.rec with | op m => ?_
  obtain ⟨e⟩ := m
  show (_ : ComposableArrows D e) = _
  exact composable_ext fun a b hab =>
    (hF _ _ _ (mem_face t a b hab)).trans (sAr_eq_A φ hV t a b hab _).symm

theorem realize_base (P : D ⥤ E) {m : ℕ} (F : ComposableArrows D m) (G : ComposableArrows E m)
    (h : ∀ a b (hab : a ≤ b),
      Arrow.mk (P.map (F.map (homOfLE hab))) = Arrow.mk (G.map (homOfLE hab))) :
    SSet.yonedaEquiv.symm F ≫ nerveMap P = SSet.yonedaEquiv.symm G := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show (_ : ComposableArrows E m) = _
  exact composable_ext h

theorem realize_delta {k : ℕ} (F : ComposableArrows D (k + 2)) (G : ComposableArrows D (k + 1))
    (h : ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Arrow.mk (F.map (homOfLE
      (Fin.castSucc_le_castSucc_iff.2 hab))) = Arrow.mk (G.map (homOfLE hab))) :
    stdSimplex.δ (Fin.last (k + 2)) ≫ (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 2⦌)).symm F =
      (SSet.yonedaEquiv (X := nerve D) (n := ⦋k + 1⦌)).symm G := by
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  show (_ : ComposableArrows D (k + 1)) = _
  exact composable_ext fun a b hab => (arrow_idx F (Fin.succAbove_last_apply a)
    (Fin.succAbove_last_apply b) _ _).trans (h a b hab)

end Realize

section RelLim
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

def IsRelProd {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i) : Prop :=
  ∀ (y : D) (β : P.obj y ⟶ P.obj x) (g : ∀ i, y ⟶ X i), (∀ i, P.map (g i) = β ≫ P.map (f i)) →
    ∃! h : y ⟶ x, P.map h = β ∧ ∀ i, h ≫ f i = g i

theorem mem_bd {k e : ℕ} (g : ⦋e⦌ ⟶ ⦋k + 1⦌) (j : Fin (k + 2)) (hj : ∀ l, g.toOrderHom l ≠ j) :
    stdSimplex.objMk g.toOrderHom ∈ (boundary.{0} (k + 1)).obj (op ⦋e⦌) :=
  (mem_boundary_iff_notMem_range _).2 ⟨j, fun ⟨l, hl⟩ => hj l hl⟩

theorem mem_hn {k e : ℕ} (g : ⦋e⦌ ⟶ ⦋k + 2⦌) (j : Fin (k + 3)) (hj0 : j ≠ Fin.last _)
    (hj : ∀ l, g.toOrderHom l ≠ j) :
    stdSimplex.objMk g.toOrderHom ∈ (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋e⦌) :=
  (mem_horn_iff_notMem_range _ _).2 ⟨j, hj0, fun ⟨l, hl⟩ => hj l hl⟩

theorem hVB (k : ℕ) (a : Fin (k + 2)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ a).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋0⦌) :=
  mem_bd _ (if a = 0 then Fin.last _ else 0) fun _ h => by
    change a = _ at h
    split_ifs at h with h0
    · subst h0; exact absurd h (by simp [Fin.ext_iff])
    · exact h0 h

theorem hVH (k : ℕ) (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.const ⦋0⦌ ⦋k + 2⦌ a).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋0⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp [Fin.ext_iff]) fun _ h => by
    change a = _ at h
    split_ifs at h with h0
    · subst h0; exact absurd h (by simp [Fin.ext_iff])
    · exact h0 h

theorem hmBself {k : ℕ} (a : Fin (k + 2)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (boundary.{0} (k + 1)).obj (op ⦋1⦌) :=
  mem_bd _ (if a = 0 then Fin.last _ else 0) fun l h => by
    fin_cases l <;>
    · change a = _ at h
      split_ifs at h with h0
      · subst h0; exact absurd h (by simp [Fin.ext_iff])
      · exact h0 h

theorem hmHself {k : ℕ} (a : Fin (k + 3)) :
    stdSimplex.objMk (SimplexCategory.mkOfLe a a le_rfl).toOrderHom ∈
      (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) :=
  mem_hn _ (if a = 0 then 1 else 0) (by split_ifs <;> simp [Fin.ext_iff]) fun l h => by
    fin_cases l <;>
    · change a = _ at h
      split_ifs at h with h0
      · subst h0; exact absurd h (by simp [Fin.ext_iff])
      · exact h0 h

theorem relLim_core {n k : ℕ} {x : D} {X : Fin n → D} {f : ∀ i, x ⟶ X i} (hf : IsRelProd P f)
    (ω₀ : (∂Δ[k + 1] : SSet.{0}) ⟶ nerve D)
    (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ nerve D))
    (G₀ : ComposableArrows E (k + 1)) (G : Fin n → ComposableArrows E (k + 2))
    (hx : sV ω₀ (hVB k) (Fin.last _) = x)
    (he : ∀ i hle hm, Arrow.mk (sA (σ i) (hVH k) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      hle hm) = Arrow.mk (f i))
    (hc : ∀ i (a b : Fin (k + 2)) hab hm hab' hm', Arrow.mk (sA (σ i) (hVH k) a.castSucc b.castSucc
      hab' hm') = Arrow.mk (sA ω₀ (hVB k) a b hab hm))
    (hB : ∀ a b hab hm, Arrow.mk (P.map (sA ω₀ (hVB k) a b hab hm)) =
      Arrow.mk (G₀.map (homOfLE hab)))
    (hH : ∀ i a b hab hm, Arrow.mk (P.map (sA (σ i) (hVH k) a b hab hm)) =
      Arrow.mk ((G i).map (homOfLE hab)))
    (hG : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((G i).map (homOfLE hab')) =
      Arrow.mk (G₀.map (homOfLE hab))) :
    ∃ Ω : ComposableArrows D (k + 1),
      (∀ (a b : Fin (k + 2)) (hab : a ≤ b) hm,
        Arrow.mk (Ω.map (homOfLE hab)) = Arrow.mk (sA ω₀ (hVB k) a b hab hm)) ∧
      (∀ (a b : Fin (k + 2)) (hab : a ≤ b),
        Arrow.mk (P.map (Ω.map (homOfLE hab))) = Arrow.mk (G₀.map (homOfLE hab))) ∧
      ∀ i, ∃ Sg : ComposableArrows D (k + 2),
        (∀ (a b : Fin (k + 3)) (hab : a ≤ b) hm,
          Arrow.mk (Sg.map (homOfLE hab)) = Arrow.mk (sA (σ i) (hVH k) a b hab hm)) ∧
        (∀ (a b : Fin (k + 3)) (hab : a ≤ b),
          Arrow.mk (P.map (Sg.map (homOfLE hab))) = Arrow.mk ((G i).map (homOfLE hab))) ∧
        ∀ (a b : Fin (k + 2)) (hab : a ≤ b), Arrow.mk (Sg.map (homOfLE
          (Fin.castSucc_le_castSucc_iff.2 hab))) = Arrow.mk (Ω.map (homOfLE hab)) := by
  set L := Fin.last (k + 1)
  set W := sV ω₀ (hVB k)
  have hL0 : L.castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last _
  have h0L : (0 : Fin (k + 3)) ≠ L.castSucc := fun h => by simp [Fin.ext_iff, L] at h
  have h0l : (0 : Fin (k + 3)) ≠ Fin.last _ := fun h => by simp [Fin.ext_iff] at h
  have hmB : ∀ a b (hab : a ≤ b), b ≠ L →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (boundary.{0} (k + 1)).obj (op ⦋1⦌) := fun a b hab hb =>
    mem_bd _ L fun l => by
      fin_cases l
      · exact fun h => hb (le_antisymm (Fin.le_last _) (h ▸ hab))
      · exact hb
  have hmHl : ∀ a : Fin (k + 3), stdSimplex.objMk (SimplexCategory.mkOfLe a (Fin.last _)
      (Fin.le_last _)).toOrderHom ∈ (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a =>
    mem_hn _ (if a = L.castSucc then 0 else L.castSucc) (by split_ifs; exacts [h0l, hL0])
      fun l => by
        fin_cases l
        · change a ≠ _; split_ifs with h
          · exact fun h' => h0L (h'.symm.trans h)
          · exact fun h' => h h'
        · change Fin.last _ ≠ _; split_ifs; exacts [h0l.symm, hL0.symm]
  have hmH : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), b < L.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab hb =>
    mem_hn _ L.castSucc hL0 fun l => by
      fin_cases l
      · exact (lt_of_le_of_lt hab hb).ne
      · exact hb.ne
  have hTB : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c), c ≠ L →
      stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
        (boundary.{0} (k + 1)).obj (op ⦋2⦌) := fun a b c hab hbc hc =>
    mem_bd _ L fun l => by
      have hc' : c < L := Fin.lt_last_iff_ne_last.2 hc
      fin_cases l
      · exact (lt_of_le_of_lt (hab.trans hbc) hc').ne
      · exact (lt_of_le_of_lt hbc hc').ne
      · exact hc
  have hTH : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (k + 3)), j ≠ Fin.last _ → j ≠ a →
      j ≠ b → j ≠ c → stdSimplex.objMk (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋2⦌) := fun a b c hab hbc j hj ha hb hc =>
    mem_hn _ j hj fun l => by
      fin_cases l
      · exact ha.symm
      · exact hb.symm
      · exact hc.symm
  have hPV : ∀ a, P.obj (W a) = G₀.obj a := fun a =>
    congrArg Arrow.left (hB a a le_rfl (hmBself a))
  have hWH : ∀ i a, W a = sV (σ i) (hVH k) a.castSucc := fun i a =>
    (congrArg Arrow.left (hc i a a le_rfl (hmBself a) le_rfl (hmHself _))).symm
  have hXH : ∀ i, sV (σ i) (hVH k) (Fin.last _) = X i := fun i =>
    congrArg Arrow.right (he i (Fin.le_last _) (hmHl _))
  have hxH : ∀ i, sV (σ i) (hVH k) L.castSucc = x := fun i =>
    congrArg Arrow.left (he i (Fin.le_last _) (hmHl _))
  have hmHcs : ∀ (a b : Fin (k + 2)) (hab : a.castSucc ≤ b.castSucc) (j : Fin (k + 2)), j ≠ a →
      j ≠ b → stdSimplex.objMk (SimplexCategory.mkOfLe a.castSucc b.castSucc hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab j ha hb =>
    mem_hn _ j.castSucc (Fin.castSucc_ne_last _) fun l => by
      fin_cases l
      · exact fun h => ha (Fin.castSucc_injective _ h).symm
      · exact fun h => hb (Fin.castSucc_injective _ h).symm
  have hlt : ∀ b : Fin (k + 3), b ≠ Fin.last _ → b ≠ L.castSucc → b < L.castSucc := by
    intro b h1 h2
    simp only [ne_eq, Fin.ext_iff, Fin.val_last, Fin.coe_castSucc, L] at h1 h2
    rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, Fin.val_last, L]; omega
  have hne : ∀ a : Fin (k + 3), a ≤ L.castSucc → a ≠ Fin.last _ := fun a ha h =>
    hL0 (le_antisymm (Fin.le_last _) (h ▸ ha))
  let gg : ∀ a i, W a ⟶ X i := fun a i => eqToHom (hWH i a) ≫
    sA (σ i) (hVH k) a.castSucc (Fin.last _) (Fin.le_last _) (hmHl _) ≫ eqToHom (hXH i)
  let β : ∀ a, P.obj (W a) ⟶ P.obj x := fun a => eqToHom (hPV a) ≫
    G₀.map (homOfLE (Fin.le_last a)) ≫ eqToHom ((hPV L).symm.trans (congrArg P.obj hx))
  have hg : ∀ a i, P.map (gg a i) = β a ≫ P.map (f i) := fun a i => by
    refine arrow_eq ((arrow_map P (arrow_conj _ _ _)).trans ((hH i _ _ _ _).trans ?_))
    refine Eq.trans (by rw [← Functor.map_comp]; rfl) (arrow_comp
      ((G i).map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))))
      ((G i).map (homOfLE (Fin.le_last L.castSucc))) _ _
      ((hG i a L (Fin.le_last a) _).trans (arrow_conj _ _ _).symm)
      ((hH i _ _ (Fin.le_last _) (hmHl _)).symm.trans (arrow_map P (he i _ _))))
  choose hA hAspec using fun a => hf (W a) (β a) (fun i => gg a i) (hg a)
  have K2 : ∀ a hm, hA a = sA ω₀ (hVB k) a L (Fin.le_last a) hm ≫ eqToHom hx := fun a hm => by
    obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hm
    have hja : j ≠ a := fun h => hj ⟨0, h.symm⟩
    have hjL : j ≠ L := fun h => hj ⟨1, h.symm⟩
    refine ((hAspec a).2 _ ⟨?_, fun i => ?_⟩).symm
    · exact arrow_eq ((arrow_map P (arrow_comp_eqToHom _ _)).trans
        ((hB _ _ _ _).trans (arrow_conj _ _ _).symm))
    · refine arrow_eq ((arrow_comp _ _ _ _ ((arrow_comp_eqToHom _ _).trans
        (hc i a L _ hm (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last a))
          (hmHcs _ _ _ j hja hjL)).symm) (he i (Fin.le_last _) (hmHl _)).symm).trans ?_)
      refine (congrArg Arrow.mk (sA_comp _ _ _ _ _ _ _ (hTH _ _ _ _ _ j.castSucc
        (Fin.castSucc_ne_last _) (fun h => hja (Fin.castSucc_injective _ h))
        (fun h => hjL (Fin.castSucc_injective _ h)) (Fin.castSucc_ne_last _)) _ _
        (hmHl _))).trans ?_
      exact (arrow_conj _ _ _).symm
  let Ωm : ∀ a b : Fin (k + 2), a ≤ b → (W a ⟶ W b) := fun a b hab =>
    if hb : b = L then hA a ≫ eqToHom (hx.symm.trans (congrArg W hb.symm))
    else sA ω₀ (hVB k) a b hab (hmB a b hab hb)
  have ΩmL : ∀ a hab, Arrow.mk (Ωm a L hab) = Arrow.mk (hA a) := fun a hab => by
    simp only [Ωm]; rw [dif_pos trivial]; exact arrow_comp_eqToHom _ _
  have ΩmB : ∀ a b hab (hb : b ≠ L), Ωm a b hab = sA ω₀ (hVB k) a b hab (hmB a b hab hb) :=
    fun a b hab hb => by simp only [Ωm]; rw [dif_neg hb]
  have Ω_id : ∀ a, Ωm a a le_rfl = 𝟙 _ := fun a => by
    by_cases ha : a = L
    · subst ha
      exact arrow_eq ((ΩmL _ _).trans ((congrArg Arrow.mk (K2 _ (hmBself _))).trans
        ((arrow_comp_eqToHom _ _).trans (congrArg Arrow.mk (sA_self _ _ _ _)))))
    · rw [ΩmB a a le_rfl ha]; exact sA_self _ _ _ _
  have Ω_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      Ωm a c (hab.trans hbc) = Ωm a b hab ≫ Ωm b c hbc := by
    intro a b c hab hbc
    by_cases hc' : c = L
    · subst hc'
      by_cases hb : b = L
      · subst hb; rw [Ω_id, Category.comp_id]
      · have haL : a.castSucc ≠ L.castSucc := fun h =>
          hb (le_antisymm (Fin.le_last _) ((Fin.castSucc_injective _ h) ▸ hab))
        have key : sA ω₀ (hVB k) a b hab (hmB a b hab hb) ≫ hA b = hA a := by
          refine (hAspec a).2 _ ⟨?_, fun i => ?_⟩
          · rw [P.map_comp, (hAspec b).1.1]
            refine arrow_eq ((arrow_comp _ _ _ _ (hB _ _ _ _) (arrow_conj _ _ _)).trans ?_)
            exact (Eq.trans (by rw [← Functor.map_comp]; rfl) (arrow_conj _ _ _).symm)
          · rw [Category.assoc, (hAspec b).1.2 i]
            refine arrow_eq ((arrow_comp _ _ _ _ (hc i a b hab _
              (Fin.castSucc_le_castSucc_iff.2 hab) (hmHcs _ _ _ L (Ne.symm (fun h =>
                haL (congrArg Fin.castSucc h))) (Ne.symm hb))).symm (arrow_conj _ _ _)).trans ?_)
            refine (congrArg Arrow.mk (sA_comp _ _ _ _ _ _ _ (hTH _ _ _ _ _ L.castSucc hL0
              (Ne.symm haL) (fun h => hb (Fin.castSucc_injective _ h).symm) hL0) _ _
              (hmHl _))).trans ?_
            exact (arrow_conj _ _ _).symm
        simp only [Ωm]; rw [dif_pos trivial, dif_pos trivial, dif_neg hb, ← key, Category.assoc]
    · have hb : b ≠ L := (lt_of_le_of_lt hbc (Fin.lt_last_iff_ne_last.2 hc')).ne
      rw [ΩmB a c _ hc', ΩmB a b hab hb, ΩmB b c hbc hc']
      exact (sA_comp _ _ _ _ _ hab hbc (hTB a b c hab hbc hc') _ _ _).symm
  let Ω : ComposableArrows D (k + 1) :=
    { obj := W
      map := fun {a b} φ => Ωm a b (leOfHom φ)
      map_id := Ω_id
      map_comp := fun {a b c} φ ψ => Ω_comp a b c (leOfHom φ) (leOfHom ψ) }
  have Ω1 : ∀ (a b : Fin (k + 2)) (hab : a ≤ b) hm,
      Arrow.mk (Ω.map (homOfLE hab)) = Arrow.mk (sA ω₀ (hVB k) a b hab hm) := by
    intro a b hab hm
    change Arrow.mk (Ωm a b hab) = _
    by_cases hb : b = L
    · subst hb
      exact (ΩmL _ _).trans ((congrArg Arrow.mk (K2 a hm)).trans (arrow_comp_eqToHom _ _))
    · rw [ΩmB a b hab hb]
  have Ω2 : ∀ (a b : Fin (k + 2)) (hab : a ≤ b),
      Arrow.mk (P.map (Ω.map (homOfLE hab))) = Arrow.mk (G₀.map (homOfLE hab)) := by
    intro a b hab
    change Arrow.mk (P.map (Ωm a b hab)) = _
    by_cases hb : b = L
    · subst hb
      exact (arrow_map P (ΩmL _ _)).trans ((congrArg Arrow.mk (hAspec a).1.1).trans
        (arrow_conj _ _ _))
    · rw [ΩmB a b hab hb]; exact hB _ _ _ _
  refine ⟨Ω, Ω1, Ω2, fun i => ?_⟩
  let V := sV (σ i) (hVH k)
  have memS : ∀ (a b : Fin (k + 3)) (hab : a ≤ b), b ≠ L.castSucc →
      stdSimplex.objMk (SimplexCategory.mkOfLe a b hab).toOrderHom ∈
        (horn.{0} (k + 2) (Fin.last _)).obj (op ⦋1⦌) := fun a b hab hb => by
    by_cases hbl : b = Fin.last _
    · subst hbl; exact hmHl a
    · exact hmH a b hab (hlt b hbl hb)
  let Sm : ∀ a b : Fin (k + 3), a ≤ b → (V a ⟶ V b) := fun a b hab =>
    if hb : b = L.castSucc then
      eqToHom ((congrArg V (Fin.castSucc_castPred a (hne a (hb ▸ hab)))).symm.trans
        (hWH i _).symm) ≫ hA (a.castPred (hne a (hb ▸ hab))) ≫
          eqToHom ((hxH i).symm.trans (congrArg V hb.symm))
    else sA (σ i) (hVH k) a b hab (memS a b hab hb)
  have SmL : ∀ a hab, Arrow.mk (Sm a L.castSucc hab) = Arrow.mk (hA (a.castPred (hne a hab))) :=
    fun a hab => by simp only [Sm]; rw [dif_pos trivial]; exact arrow_conj _ _ _
  have SmB : ∀ a b hab (hb : b ≠ L.castSucc),
      Sm a b hab = sA (σ i) (hVH k) a b hab (memS a b hab hb) :=
    fun a b hab hb => by simp only [Sm]; rw [dif_neg hb]
  have hv' : ∀ (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk (Sm a.castSucc b.castSucc hab') = Arrow.mk (Ωm a b hab) := by
    intro a b hab hab'
    by_cases hb : b = L
    · subst hb
      refine (SmL _ _).trans (Eq.trans ?_ (ΩmL a hab).symm)
      rw [Fin.castPred_castSucc]
    · rw [SmB _ _ _ (fun h => hb (Fin.castSucc_injective _ h)), ΩmB a b hab hb]
      exact hc i a b hab _ hab' _
  have Sm_id : ∀ a, Sm a a le_rfl = 𝟙 _ := fun a => by
    by_cases ha : a = Fin.last _
    · rw [SmB a a le_rfl (fun h => hL0 (h.symm.trans ha))]; exact sA_self _ _ _ _
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
      exact arrow_eq ((hv' a' a' le_rfl le_rfl).trans ((congrArg Arrow.mk (Ω_id a')).trans
        (congrArg (fun Z => Arrow.mk (𝟙 Z)) (hWH i a'))))
  have Sm_comp : ∀ a b c (hab : a ≤ b) (hbc : b ≤ c),
      Sm a c (hab.trans hbc) = Sm a b hab ≫ Sm b c hbc := by
    intro a b c hab hbc
    by_cases hc' : c = Fin.last _
    · subst hc'
      by_cases hb : b = Fin.last _
      · subst hb; rw [Sm_id, Category.comp_id]
      · rw [SmB a _ _ hL0.symm, SmB b _ hbc hL0.symm]
        by_cases hb' : b = L.castSucc
        · subst hb'
          refine arrow_eq (Eq.symm ?_)
          refine (arrow_comp _ _ _ _ (SmL a hab) (he i _ _)).trans ?_
          refine (congrArg Arrow.mk ((hAspec _).1.2 i)).trans ((arrow_conj _ _ _).trans ?_)
          exact sA_congr _ _ (Fin.castSucc_castPred _ _) rfl _ _ _ _
        · have hbl := hlt b hb hb'
          rw [SmB a b hab hb']
          exact (sA_comp _ _ _ _ _ hab hbc (hTH _ _ _ _ _ L.castSucc hL0
            (lt_of_le_of_lt hab hbl).ne' hbl.ne' hL0) _ _ _).symm
    · obtain ⟨c', rfl⟩ := Fin.exists_castSucc_eq.2 hc'
      obtain ⟨b', rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : b = Fin.last _ =>
        hc' (le_antisymm (Fin.le_last _) (h ▸ hbc)))
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (fun h : a = Fin.last _ =>
        hc' (le_antisymm (Fin.le_last _) (h ▸ hab.trans hbc)))
      have hab₀ := Fin.castSucc_le_castSucc_iff.1 hab
      have hbc₀ := Fin.castSucc_le_castSucc_iff.1 hbc
      refine arrow_eq ((hv' a' c' (hab₀.trans hbc₀) _).trans ?_)
      rw [Ω_comp a' b' c' hab₀ hbc₀]
      exact arrow_comp _ _ _ _ (hv' a' b' hab₀ hab).symm (hv' b' c' hbc₀ hbc).symm
  let Sg : ComposableArrows D (k + 2) :=
    { obj := V
      map := fun {a b} φ => Sm a b (leOfHom φ)
      map_id := Sm_id
      map_comp := fun {a b c} φ ψ => Sm_comp a b c (leOfHom φ) (leOfHom ψ) }
  refine ⟨Sg, fun a b hab hm => ?_, fun a b hab => ?_, fun a b hab => hv' a b hab _⟩
  · change Arrow.mk (Sm a b hab) = _
    by_cases hb : b = L.castSucc
    · subst hb
      obtain ⟨j, hj0, hj⟩ := (mem_horn_iff_notMem_range _ _).1 hm
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hne a hab)
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj0
      have hm' := mem_bd (SimplexCategory.mkOfLe a' L (Fin.le_last a')) j' fun l => by
        fin_cases l
        · exact fun h => hj ⟨0, congrArg Fin.castSucc h⟩
        · exact fun h => hj ⟨1, congrArg Fin.castSucc h⟩
      exact (hv' a' L (Fin.le_last a') hab).trans ((Ω1 a' L _ hm').trans
        (hc i a' L _ hm' _ hm).symm)
    · rw [SmB a b hab hb]
  · change Arrow.mk (P.map (Sm a b hab)) = _
    by_cases hb : b = L.castSucc
    · subst hb
      obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 (hne a hab)
      exact (arrow_map P (hv' a' L (Fin.le_last a') hab)).trans ((Ω2 a' L (Fin.le_last a')).trans
        (hG i a' L (Fin.le_last a') hab).symm)
    · rw [SmB a b hab hb]; exact hH _ _ _ _ _

theorem up_cancel {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f ≫ up Y = g ≫ up Y) : f = g := by
  have := congrArg (· ≫ down Y) h
  simpa only [Category.assoc, up_down, Category.comp_id] using this

set_option maxHeartbeats 1000000 in
theorem isDiscreteRelativeLimit_nerve {n : ℕ} {x : D} {X : Fin n → D} (f : ∀ i, x ⟶ X i)
    (hf : IsRelProd P f) :
    IsDiscreteRelativeLimit (nerveMap P ≫ up (nerve E)) (ComposableArrows.mk₀ x)
      (fun i => ComposableArrows.mk₁ (f i)) := by
  intro k ω₀ σ τ₀ τ hω hσe hσω hτ₀ hτ hττ
  obtain ⟨G₀, rfl⟩ : ∃ G₀, SSet.yonedaEquiv.symm G₀ ≫ up (nerve E) = τ₀ :=
    ⟨SSet.yonedaEquiv (τ₀ ≫ down _), by
      rw [Equiv.symm_apply_apply, Category.assoc, down_up, Category.comp_id]⟩
  choose G hG using fun i => (⟨SSet.yonedaEquiv (τ i ≫ down _), by
      rw [Equiv.symm_apply_apply, Category.assoc, down_up, Category.comp_id]⟩ :
    ∃ G, SSet.yonedaEquiv.symm G ≫ up (nerve E) = τ i)
  obtain rfl : τ = fun i => SSet.yonedaEquiv.symm (G i) ≫ up (nerve E) :=
    funext fun i => (hG i).symm
  have hτ₀' : ∂Δ[k + 1].ι ≫ SSet.yonedaEquiv.symm G₀ = ω₀ ≫ nerveMap P :=
    up_cancel (by simpa only [Category.assoc] using hτ₀)
  have hτ' : ∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ SSet.yonedaEquiv.symm (G i) =
      σ i ≫ nerveMap P := fun i => up_cancel (by simpa only [Category.assoc] using hτ i)
  have hττ' : ∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ SSet.yonedaEquiv.symm (G i) =
      SSet.yonedaEquiv.symm G₀ := fun i => up_cancel (by simpa only [Category.assoc] using hττ i)
  have hx : sV ω₀ (hVB k) (Fin.last _) = x :=
    congrArg (fun z : ComposableArrows D 0 => z.obj 0) (hω _
      (stdSimplex.obj₀Equiv.injective (by rw [Equiv.apply_symm_apply]; rfl)))
  have he : ∀ i hle hm, Arrow.mk (sA (σ i) (hVH k) (Fin.last (k + 1)).castSucc (Fin.last (k + 2))
      hle hm) = Arrow.mk (f i) := fun i hle hm => by
    have hq : (σ i).app _ (ss _ hm) = ComposableArrows.mk₁ (f i) := by
      refine Eq.trans ?_ (hσe i)
      congr 1
      exact Subtype.ext (DFunLike.ext _ _ fun l => by fin_cases l <;> rfl)
    exact (sAr_eq_A (σ i) (hVH k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm.trans
      (congrArg (fun z : ComposableArrows D 1 => Arrow.mk (z.map (homOfLE (Fin.zero_le 1)))) hq)
  have hc : ∀ i (a b : Fin (k + 2)) hab hm hab' hm', Arrow.mk (sA (σ i) (hVH k) a.castSucc
      b.castSucc hab' hm') = Arrow.mk (sA ω₀ (hVB k) a b hab hm) := by
    intro i a b hab hm hab' hm'
    have ht : (stdSimplex.δ (Fin.last (k + 2))).app _ (ss _ hm).1 =
        stdSimplex.objMk (SimplexCategory.mkOfLe a.castSucc b.castSucc hab').toOrderHom :=
      DFunLike.ext _ _ fun l => by fin_cases l <;> exact Fin.succAbove_last_apply _
    exact (sAr_eq_A (σ i) (hVH k) (ss _ hm') 0 1 (Fin.zero_le 1) hm').symm.trans
      ((congrArg (fun z : ComposableArrows D 1 => Arrow.mk (z.map (homOfLE (Fin.zero_le 1))))
        (hσω i _ (ss _ hm) (ss _ hm') ht.symm)).trans
          (sAr_eq_A ω₀ (hVB k) (ss _ hm) 0 1 (Fin.zero_le 1) hm))
  have hB : ∀ a b hab hm, Arrow.mk (P.map (sA ω₀ (hVB k) a b hab hm)) =
      Arrow.mk (G₀.map (homOfLE hab)) := fun a b hab hm =>
    (arrow_map P (sAr_eq_A ω₀ (hVB k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (congrArg (fun φ : (∂Δ[k + 1] : SSet.{0}) ⟶ nerve E => Arrow.mk
        ((φ.app _ (ss _ hm) : ComposableArrows E 1).map (homOfLE (Fin.zero_le 1)))) hτ₀'.symm)
  have hH : ∀ i a b hab hm, Arrow.mk (P.map (sA (σ i) (hVH k) a b hab hm)) =
      Arrow.mk ((G i).map (homOfLE hab)) := fun i a b hab hm =>
    (arrow_map P (sAr_eq_A (σ i) (hVH k) (ss _ hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (congrArg (fun φ : (Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ nerve E => Arrow.mk
        ((φ.app _ (ss _ hm) : ComposableArrows E 1).map (homOfLE (Fin.zero_le 1))))
          (hτ' i).symm)
  have hGG : ∀ i (a b : Fin (k + 2)) (hab : a ≤ b) (hab' : a.castSucc ≤ b.castSucc),
      Arrow.mk ((G i).map (homOfLE hab')) = Arrow.mk (G₀.map (homOfLE hab)) := by
    intro i a b hab hab'
    have h := congrArg SSet.yonedaEquiv (hττ' i)
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    exact (arrow_idx (G i) (Fin.succAbove_last_apply a).symm (Fin.succAbove_last_apply b).symm
      hab' _).trans (congrArg (fun z : ComposableArrows E (k + 1) =>
        Arrow.mk (z.map (homOfLE hab))) h)
  obtain ⟨Ω, hΩ1, hΩ2, hS⟩ := relLim_core P hf ω₀ σ G₀ G hx he hc hB hH hGG
  refine ⟨SSet.yonedaEquiv.symm Ω, realize ω₀ (hVB k) Ω hΩ1,
    by rw [← Category.assoc, realize_base P Ω G₀ hΩ2], fun i => ?_⟩
  obtain ⟨Sg, h1, h2, h3⟩ := hS i
  exact ⟨SSet.yonedaEquiv.symm Sg, realize (σ i) (hVH k) Sg h1,
    by rw [← Category.assoc, realize_base P Sg (G i) h2], realize_delta Sg Ω h3⟩

end RelLim

section Genuine

abbrev assObj (n : ℕ) : Assoc := n

def inertLift {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n) (s : Fin n → Fin m)
    (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) : Ass.Hom m n where
  toFinPointed := g
  fibre j := [s j]
  nodup _ := List.nodup_singleton _
  mem_fibre a j := by rw [List.mem_singleton, hs]

theorem exists_inert_section {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (hg : FinPointed.inert g) :
    ∃ s : Fin n → Fin m, ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j := by
  have hne : ∀ j, ∃ a : Fin m, g.hom.toFun (some a) = some j := fun j => by
    obtain ⟨a, ha, -⟩ := hg j
    cases a with
    | none => exact absurd (g.hom.map_point.symm.trans ha) (by simp)
    | some a => exact ⟨a, ha⟩
  choose s hs using hne
  refine ⟨s, fun a j => ⟨fun h => ?_, fun h => h ▸ hs j⟩⟩
  obtain ⟨_, -, hu⟩ := hg j
  exact Option.some_injective _ ((hu (some a) h).trans (hu (some (s j)) (hs j)).symm)

theorem flatMap_inertLift {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n) (s : Fin n → Fin m)
    (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) (l : List (Fin m))
    (hl : ∀ a ∈ l, g.hom.toFun (some a) ≠ none) :
    (l.filterMap fun a => g.hom.toFun (some a)).flatMap (fun j => [s j]) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hl a (List.mem_cons_self ..))
    rw [List.filterMap_cons_some (f := fun a => g.hom.toFun (some a)) hj, List.flatMap_cons,
      ih fun b hb => hl b (List.mem_cons_of_mem _ hb),
      ← (hs a j).1 hj]
    rfl

theorem isStrongCocart_inertLift {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (s : Fin n → Fin m) (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) :
    IsStrongCocart Ass.toFinPointed
      (show assObj m ⟶ assObj n from inertLift g s hs) := by
  intro z g' β hβ
  have hβ' : ∀ a, g'.toFinPointed.hom.toFun a = β.hom.toFun (g.hom.toFun a) := fun a =>
    (congrArg (fun φ : FinPointed.of m ⟶ _ => φ.hom.toFun a) hβ).symm
  have hnone : ∀ k, ∀ a ∈ g'.fibre k, g.hom.toFun (some a) ≠ none := fun k a ha h => by
    have := (g'.mem_fibre a k).1 ha
    rw [hβ', h] at this
    exact absurd (β.hom.map_point.symm.trans this) (by simp only [reduceCtorEq, not_false_eq_true])
  let h : Ass.Hom n z :=
    { toFinPointed := β
      fibre k := (g'.fibre k).filterMap fun a => g.hom.toFun (some a)
      nodup k := (g'.nodup k).filterMap fun a a' j ha ha' =>
        ((hs a j).1 ha).trans ((hs a' j).1 ha').symm
      mem_fibre j k := by
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨a, ha, hj⟩
          have := (g'.mem_fibre a k).1 ha
          rwa [hβ', hj] at this
        · intro hk
          refine ⟨s j, (g'.mem_fibre _ _).2 ?_, (hs _ _).2 rfl⟩
          rw [hβ', (hs _ _).2 rfl, hk] }
  refine ⟨h, ⟨Ass.Hom.ext hβ (funext fun k => flatMap_inertLift g s hs _ (hnone k)), rfl⟩, ?_⟩
  rintro h₁ ⟨hc, hP⟩
  have hf : ∀ k, (h₁.fibre k).flatMap (fun j => [s j]) = g'.fibre k := fun k =>
    congrArg (fun φ : Ass.Hom m z => φ.fibre k) hc
  refine Ass.Hom.ext hP (funext fun k => ?_)
  change h₁.fibre k = (g'.fibre k).filterMap fun a => g.hom.toFun (some a)
  rw [← hf k, ← List.map_eq_flatMap, List.filterMap_map]
  conv_lhs => rw [← List.filterMap_some (l := h₁.fibre k)]
  exact List.filterMap_congr fun j _ => ((hs _ _).2 rfl).symm

theorem col_eq_of_coloring {I : Type} {X : I → LM.Color} {Y : LM.Color} {i : I}
    (h : LM.IsColoring X Y [i]) : X i = Y := by
  obtain ⟨k, hk⟩ := h
  change [X i] = _ at hk
  cases hY : Y <;> rw [hY] at hk <;> rcases k with _ | _ | k <;>
    simp_all [List.replicate_succ]

theorem coloring_of_comp {x y z : LM} (f : x ⟶ y) (hA : Ass.Hom y.n z.n) (g : x ⟶ z)
    (hc : (show assObj x.n ⟶ assObj y.n from f.toAss) ≫ (show assObj y.n ⟶ assObj z.n from hA) =
      g.toAss)
    (hf : ∀ j, (f.toAss.fibre j).map x.col = [y.col j]) (k : Fin z.n) :
    LM.IsColoring y.col (z.col k) (hA.fibre k) := by
  obtain ⟨K, hK⟩ := g.coloring k
  refine ⟨K, Eq.trans ?_ hK⟩
  have h1 : g.toAss.fibre k = (hA.fibre k).flatMap f.toAss.fibre :=
    (congrArg (fun φ : Ass.Hom x.n z.n => φ.fibre k) hc).symm
  change (hA.fibre k).map y.col = (g.toAss.fibre k).map x.col
  rw [h1, List.map_flatMap]
  simp only [hf]
  induction hA.fibre k with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl

theorem isStrongCocart_lm {x y : LM} (f : x ⟶ y)
    (hA : IsStrongCocart Ass.toFinPointed (show assObj x.n ⟶ assObj y.n from f.toAss))
    (hf : ∀ j, (f.toAss.fibre j).map x.col = [y.col j]) :
    IsStrongCocart (LM.toAss ⋙ Ass.toFinPointed) f := by
  intro z g β hβ
  obtain ⟨H, ⟨hH1, hH2⟩, hu⟩ := hA (z := assObj z.n) g.toAss β hβ
  refine ⟨⟨H, coloring_of_comp f H g hH1 hf⟩, ⟨LM.Hom.ext hH1, hH2⟩, ?_⟩
  rintro h₁ ⟨hc1, hc2⟩
  exact LM.Hom.ext (hu h₁.toAss ⟨congrArg LM.Hom.toAss hc1, hc2⟩)

theorem isStrongCocart_lm_of_fibre {x y : LM} (f : x ⟶ y) (s : Fin y.n → Fin x.n)
    (hs : ∀ j, f.toAss.fibre j = [s j]) : IsStrongCocart (LM.toAss ⋙ Ass.toFinPointed) f := by
  have hs' : ∀ a j, f.toAss.toFinPointed.hom.toFun (some a) = some j ↔ a = s j := fun a j => by
    rw [← f.toAss.mem_fibre, hs, List.mem_singleton]
  have he : f.toAss = inertLift f.toAss.toFinPointed s hs' :=
    Ass.Hom.ext rfl (funext hs)
  have hA : IsStrongCocart Ass.toFinPointed (show assObj x.n ⟶ assObj y.n from f.toAss) := by
    rw [he]
    exact isStrongCocart_inertLift _ _ _
  have hc : ∀ j, (f.toAss.fibre j).map x.col = [y.col j] := fun j => by
    have := f.coloring j
    rw [hs] at this ⊢
    exact congrArg (fun c => [c]) (col_eq_of_coloring this)
  intro z
  exact isStrongCocart_lm f hA hc (z := z)

theorem isStrongCocart_elements {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)
    (F : D ⥤ Type) {x y : D} (f : x ⟶ y) (hf : IsStrongCocart P f) (s : F.obj x) :
    IsStrongCocart (CategoryOfElements.π F ⋙ P)
      (CategoryOfElements.homMk (F.elementsMk x s) (F.elementsMk y (F.map f s)) f rfl) := by
  intro z g β hβ
  obtain ⟨h, ⟨h1, h2⟩, hu⟩ := hf g.1 β hβ
  refine ⟨CategoryOfElements.homMk _ _ h ?_, ⟨?_, h2⟩, ?_⟩
  · change F.map h (F.map f s) = z.2
    rw [← types_comp_apply (F.map f) (F.map h), ← F.map_comp, h1]
    exact g.2
  · exact CategoryOfElements.ext _ _ _ h1
  · rintro h' ⟨hc1, hc2⟩
    exact CategoryOfElements.ext _ _ _ (hu h'.1 ⟨congrArg Subtype.val hc1, hc2⟩)

end Genuine

section GenuineOperad

def assLeg (n : ℕ) (i : Fin n) : Ass.Hom n 1 :=
  inertLift (FinPointed.proj n i) (fun _ => i) fun a j => by
    change (if a = i then some 0 else none) = some j ↔ a = i
    rw [Subsingleton.elim j 0]
    split_ifs with h <;> simp [h]

def lmLeg (x : LM) (i : Fin x.n) : x ⟶ LM.ofColor (x.col i) :=
  ⟨assLeg x.n i, fun _ => by
    change ∃ k, [x.col i] = List.replicate k LM.Color.a ++
      if x.col i = LM.Color.m then [LM.Color.m] else []
    cases x.col i
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩]⟩

theorem push_lmLeg (X : Ob) (i : Fin X.1.n) :
    modF.map (lmLeg X.1 i) X.2 = fun _ => X.2 i := by
  funext j
  change ([X.2 i] : List ℤ).sum = X.2 i
  exact List.sum_singleton

def obLeg (X : Ob) (i : Fin X.1.n) :
    X ⟶ modF.elementsMk (LM.ofColor (X.1.col i)) fun _ => X.2 i :=
  CategoryOfElements.homMk (modF.elementsMk X.1 X.2) _ (lmLeg X.1 i) (push_lmLeg X i)

theorem isStrongCocart_obLeg (X : Ob) (i : Fin X.1.n) : IsStrongCocart PiF (obLeg X i) :=
  isStrongCocart_homMk X.2 (lmLeg X.1 i) i rfl _ (push_lmLeg X i)

theorem relProd (X : Ob) : IsRelProd PiF (obLeg X) := by
  intro y β g hg
  have hg' : ∀ i, (g i).1.toAss.toFinPointed = β ≫ FinPointed.proj X.1.n i := hg
  let h : Ass.Hom y.1.n X.1.n :=
    { toFinPointed := β
      fibre i := (g i).1.toAss.fibre (0 : Fin 1)
      nodup i := (g i).1.toAss.nodup (0 : Fin 1)
      mem_fibre a i := by
        refine ((g i).1.toAss.mem_fibre a (0 : Fin 1)).trans ?_
        rw [hg']
        change (β.hom.toFun (some a)).bind
            (fun (j : Fin X.1.n) => if j = i then some 0 else none) =
          some (0 : Fin 1) ↔ β.hom.toFun (some a) = some i
        cases β.hom.toFun (some a) with
        | none => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
        | some j =>
          change (if (show Fin X.1.n from j) = i then some (0 : Fin 1) else none) = some 0 ↔
            some j = some i
          by_cases hj : j = i
          · subst hj
            exact ⟨fun _ => rfl, fun _ => if_pos rfl⟩
          · refine ⟨fun h => ?_, fun h => absurd (Option.some_injective _ h) hj⟩
            split at h
            · exact absurd ‹_› hj
            · cases h }
  let H : y.1 ⟶ X.1 := ⟨h, fun i => (g i).1.coloring (0 : Fin 1)⟩
  have hlab : modF.map H y.2 = X.2 := by
    funext i
    exact congrFun (g i).2 (0 : Fin 1)
  refine ⟨CategoryOfElements.homMk _ (modF.elementsMk X.1 X.2) H hlab, ⟨rfl, fun i => ?_⟩,
    ?_⟩
  · refine ob_hom_ext (LM.Hom.ext (assHom_ext_fibre (funext fun j => ?_)))
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact List.flatMap_singleton _ _
  · rintro h₁ ⟨-, hc⟩
    refine ob_hom_ext (LM.Hom.ext (assHom_ext_fibre (funext fun i => ?_)))
    have := congrArg (fun φ : y ⟶ _ => φ.1.toAss.fibre (0 : Fin 1)) (hc i)
    exact (List.flatMap_singleton _ _).symm.trans this

theorem qZlm_mk₁ {X Y : Ob} (φ : X ⟶ Y) :
    (qZ ≫ lmProj.{0}).app (op ⦋1⦌) (ComposableArrows.mk₁ φ : (nerve Ob) _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ (PiF.map φ)) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

theorem mk₁_eq_obLeg (X : Ob) (i : Fin X.1.n) {Y : Ob} (φ : X ⟶ Y)
    (h : (qZ ≫ lmProj.{0}).app (op ⦋1⦌) (ComposableArrows.mk₁ φ : (nerve Ob) _⦋1⦌) =
      finStarEdge (FinPointed.proj X.1.n i)) :
    (ComposableArrows.mk₁ φ : (nerve Ob) _⦋1⦌) = ComposableArrows.mk₁ (obLeg X i) := by
  rw [qZlm_mk₁] at h
  obtain ⟨⟨n, col⟩, t⟩ := Y
  obtain rfl : n = 1 := congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) h
  have hα : φ.1.toAss.toFinPointed = FinPointed.proj X.1.n i :=
    arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h)
  have hfib : φ.1.toAss.fibre (0 : Fin 1) = [i] := by
    have hmem : ∀ l, l ∈ φ.1.toAss.fibre (0 : Fin 1) ↔ l ∈ [i] := fun l => by
      rw [φ.1.toAss.mem_fibre, hα]
      exact ((assLeg X.1.n i).mem_fibre l (0 : Fin 1)).symm
    exact List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup (φ.1.toAss.nodup (0 : Fin 1)) (List.nodup_singleton i)).2 hmem)
  have hcol : X.1.col i = col 0 := by
    have := φ.1.coloring (0 : Fin 1)
    rw [hfib] at this
    exact col_eq_of_coloring this
  obtain rfl : col = fun _ => X.1.col i :=
    funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]; exact hcol.symm
  have hlab : t = fun _ => X.2 i := by
    have h0 : ((φ.1.toAss.fibre (0 : Fin 1)).map X.2).sum =
        (show Fin 1 → ℤ from t) 0 :=
      congrFun φ.2 (0 : Fin 1)
    rw [hfib] at h0
    funext j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h0.symm.trans List.sum_singleton
  subst hlab
  congr 1
  exact ob_hom_ext (LM.Hom.ext (assHom_ext_fibre (funext fun j => by
    rw [Subsingleton.elim j 0, hfib]; rfl)))

theorem ob_one (e : Ob) (h : e.1.n = 1) : ∃ (c : LM.Color) (z : ℤ),
    e = modF.elementsMk (LM.ofColor c) fun _ => z := by
  obtain ⟨⟨n, col⟩, t⟩ := e
  change n = 1 at h
  subst h
  refine ⟨col (0 : Fin 1), t (0 : Fin 1), ?_⟩
  have h1 : col = fun _ => col (0 : Fin 1) :=
    funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]
  have h2 : t = fun _ => t (0 : Fin 1) :=
    funext fun j => by rw [Subsingleton.elim (α := Fin 1) j 0]
  conv_lhs => rw [h1]
  exact congrArg (modF.elementsMk (LM.ofColor (col (0 : Fin 1)))) h2

theorem isInfinityOperad_qZ : IsInfinityOperad (qZ ≫ lmProj.{0}) := by
  refine ⟨innerFibrations_qZ_comp, ?_, ?_, ?_⟩
  · intro x g hg hx
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨g⟩ := g
    obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
    have hb : b = X.1.n := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst hb
    obtain ⟨s, hs⟩ := exists_inert_section φ hg
    let y : LM := ⟨show ℕ from c, fun j => X.1.col (s j)⟩
    let α : X.1 ⟶ y := ⟨inertLift φ s hs, fun j => by
      change ∃ k, [X.1.col (s j)] = List.replicate k LM.Color.a ++
        if X.1.col (s j) = LM.Color.m then [LM.Color.m] else []
      cases X.1.col (s j)
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]⟩
    let α' := CategoryOfElements.homMk (modF.elementsMk X.1 X.2)
      (modF.elementsMk y (modF.map α X.2)) α rfl
    refine ⟨ComposableArrows.mk₁ α', ComposableArrows.ext₀ rfl, (qZlm_mk₁ α').trans rfl,
      ?_⟩
    exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _
      (isStrongCocart_elements _ modF α (isStrongCocart_lm_of_fibre α s fun _ => rfl) X.2))
  · intro m x e hx he
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    have hX : X.1.n = m := congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    subst hX
    have he' : e = fun i => ComposableArrows.mk₁ (obLeg X i) := funext fun i => by
      obtain ⟨h1, h2, -⟩ := he i
      obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i)
      rw [hφ] at h1 h2 ⊢
      have hb : b = X := congrArg (fun z : ComposableArrows Ob 0 => z.obj 0) h1
      subst hb
      exact mk₁_eq_obLeg _ i φ h2
    rw [he']
    exact isDiscreteRelativeLimit_nerve PiF (obLeg X) (relProd X)
  · intro m c hc
    have hn : ∀ i, ((c i).obj 0).1.n = 1 := fun i =>
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i)
    choose col lab hcl using fun i => ob_one _ (hn i)
    let X : Ob := modF.elementsMk ⟨m, col⟩ lab
    refine ⟨ComposableArrows.mk₀ X, fun i => ComposableArrows.mk₁ (obLeg X i), rfl,
      fun i => ⟨ComposableArrows.ext₀ rfl, ComposableArrows.ext₀ (hcl i).symm,
        (qZlm_mk₁ _).trans rfl, isCocartesianEdge_comp_up _ _
          (isCocartesianEdge_nerveMap _ _ (isStrongCocart_obLeg X i))⟩⟩

end GenuineOperad

section GenuineEnrichment

theorem isInvertibleEdge_mk₁ {C : Type} [Category.{0} C] {x y : C} (f : x ⟶ y) [IsIso f] :
    (nerve C).IsInvertibleEdge (ComposableArrows.mk₁ f) := by
  have h₁ : Nonempty (Edge.CompStruct (nerve.edgeMk f) (nerve.edgeMk (inv f))
      (nerve.edgeMk (𝟙 _))) := (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.hom_inv_id f)
  have h₂ : Nonempty (Edge.CompStruct (nerve.edgeMk (inv f)) (nerve.edgeMk f)
      (nerve.edgeMk (𝟙 _))) := (nerve.nonempty_compStruct_iff _ _ _).2 (IsIso.inv_hom_id f)
  rw [nerve.edgeMk_id] at h₁ h₂
  exact ⟨Edge.InvStruct.ofEq ⟨nerve.edgeMk (inv f), h₁.some, h₂.some⟩ rfl⟩

theorem isIso_of_invStruct {D : Type} [Category.{0} D] {x y : D} (f : x ⟶ y)
    (I : Edge.InvStruct (nerve.edgeMk f)) : IsIso f := by
  have h₁ := (nerve.homEquiv_comp I.homInvId).trans (nerve.homEquiv_id _)
  have h₂ := (nerve.homEquiv_comp I.invHomId).trans (nerve.homEquiv_id _)
  rw [nerve.homEquiv_edgeMk] at h₁ h₂
  exact ⟨⟨nerve.homEquiv I.inv, h₁, h₂⟩⟩

theorem isIsofibration_qZ : IsIsofibration qZ := by
  refine ⟨innerFibrations_qZ, fun x e he hinv => ?_⟩
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨e⟩ := e
  obtain ⟨b, c, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hb : b = X.1 := congrArg (fun z : lmNerve.{0} _⦋0⦌ => z.down.obj 0) he
  subst hb
  obtain ⟨I⟩ := hinv
  have : IsIso α := isIso_of_invStruct α ((I.map (down (nerve LM))).ofEq rfl)
  let α' := CategoryOfElements.homMk (modF.elementsMk X.1 X.2)
    (modF.elementsMk c (modF.map α X.2)) α rfl
  let β' := CategoryOfElements.homMk (modF.elementsMk c (modF.map α X.2))
    (modF.elementsMk X.1 X.2) (inv α) (by
      change (modF.map α ≫ modF.map (inv α)) X.2 = X.2
      rw [← Functor.map_comp, IsIso.hom_inv_id]
      simp)
  have : IsIso α' :=
    ⟨⟨β', ob_hom_ext (IsIso.hom_inv_id α), ob_hom_ext (IsIso.inv_hom_id α)⟩⟩
  exact ⟨ComposableArrows.mk₁ α', ComposableArrows.ext₀ rfl,
    qZ_edgeMk α', isInvertibleEdge_mk₁ α'⟩

theorem isInertOver_qZ (e : (nerve Ob) _⦋1⦌) (he : IsInertOver (qZ ≫ lmProj.{0}) e) :
    IsInertOver lmProj.{0} (qZ.app _ e) := by
  obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hin : FinPointed.inert φ.1.toAss.toFinPointed := he.1
  obtain ⟨s, hs⟩ := exists_inert_section _ hin
  have hfib : ∀ j, φ.1.toAss.fibre j = [s j] := fun j => by
    have hmem : ∀ l, l ∈ φ.1.toAss.fibre j ↔ l ∈ [s j] := fun l => by
      rw [φ.1.toAss.mem_fibre, hs, List.mem_singleton]
    exact List.perm_singleton.1
      ((List.perm_ext_iff_of_nodup (φ.1.toAss.nodup j) (List.nodup_singleton _)).2 hmem)
  have hq : qZ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ : (nerve Ob) _⦋1⦌) = lmEdge φ.1 :=
    qZ_edgeMk φ
  rw [hq]
  refine ⟨hin, ?_⟩
  change IsCocartesianEdge (down (nerve LM) ≫ nerveMap (LM.toAss ⋙ Ass.toFinPointed) ≫
    up (nerve FinPointed)) _
  refine isCocartesianEdge_down_comp _ _ (isCocartesianEdge_comp_up _ _ ?_)
  exact isCocartesianEdge_nerveMap _ φ.1 (isStrongCocart_lm_of_fibre φ.1 s hfib)

theorem isFibrationOfOperads_qZ : IsFibrationOfOperads lmProj.{0} qZ :=
  ⟨isIsofibration_qZ, isInfinityOperad_qZ, isInertOver_qZ,
    inferInstanceAs (Quasicategory ((SSet.uliftFunctor.{0, 0}).obj (nerve LM)))⟩

def weakEnrichmentZ : WeakEnrichment (lmAlgebraProj qZ) (lmModuleFiber qZ) where
  total := nerve Ob
  q := qZ
  isFibration := isFibrationOfOperads_qZ
  toAlgebra := 𝟙 _
  toAlgebra_comm := Category.id_comp _
  isEquivalence_toAlgebra := isCategoricalEquivalence_id' _
  toModule := 𝟙 _
  isEquivalence_toModule := isCategoricalEquivalence_id' _

end GenuineEnrichment

end HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule
