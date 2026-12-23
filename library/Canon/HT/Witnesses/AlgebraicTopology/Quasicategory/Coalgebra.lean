import Canon.AlgebraicTopology.Quasicategory.Coalgebra
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.LinearAlgebra.Coevaluation
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Flat.Basic

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Coalgebra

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

/-- `f : x ⟶ y` is Cartesian for `P` in the strong (1-categorical) sense. -/
def IsStrongCart {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E) {x y : D}
    (f : x ⟶ y) : Prop :=
  ∀ {z : D} (g : z ⟶ y) (β : P.obj z ⟶ P.obj x), β ≫ P.map f = P.map g →
    ∃! h : z ⟶ x, h ≫ f = g ∧ P.map h = β

theorem IsStrongCart.of_arrow {D E : Type} [Category.{0} D] [Category.{0} E] {P : D ⥤ E}
    {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'} (hf : IsStrongCart P f)
    (h : Arrow.mk f' = Arrow.mk f) : IsStrongCart P f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {n : ℕ}

/-- The vertex `n + 1` (one before the last) of `Δ[n+2]`. -/
def m1 : Fin (n + 3) := ⟨n + 1, by omega⟩

/-- The vertex `n` (two before the last) of `Δ[n+2]`. -/
def m2 : Fin (n + 3) := ⟨n, by omega⟩

/-- The simplex of `Λ[n+2, n+2]` given by `g`, which misses a vertex `j ≠ n+2`. -/
def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ Fin.last _ ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, Fin.last _] : SSet.{0}) ⟶ nerve D)

/-- The arrow `k → k'` of `σ` on a horn simplex `t`. -/
def ar {d : ℕ} (t : (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, Fin.last _] : SSet.{0}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

theorem ar_eq_of {d d' : ℕ} (t : (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋d⦌)
    (t' : (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋d'⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (l l' : Fin (d' + 1)) (h' : l ≤ l') (e₁ : t.1 k = t'.1 l) (e₂ : t.1 k' = t'.1 l') :
    ar σ t k k' h = ar σ t' l l' h' := by
  have h₁ := ar_map σ t (SimplexCategory.mkOfLe k k' h) 0 1 (Fin.zero_le _)
  have h₂ := ar_map σ t' (SimplexCategory.mkOfLe l l' h') 0 1 (Fin.zero_le _)
  have he : (Λ[n + 2, Fin.last _] : SSet.{0}).map (SimplexCategory.mkOfLe k k' h).op t =
      (Λ[n + 2, Fin.last _] : SSet.{0}).map (SimplexCategory.mkOfLe l l' h').op t' :=
    Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i; exacts [e₁, e₂])
  rw [he] at h₁
  exact h₂.symm.trans h₁ |>.symm

theorem m1_ne_last : (m1 : Fin (n + 3)) ≠ Fin.last _ := fun h => by
  simp [m1, Fin.ext_iff] at h

theorem m2_ne_last : (m2 : Fin (n + 3)) ≠ Fin.last _ := fun h => by
  simp [m2, Fin.ext_iff] at h

theorem m2_ne_m1 : (m2 : Fin (n + 3)) ≠ m1 := fun h => by
  simp [m1, m2, Fin.ext_iff] at h

/-- A vertex `j ≠ n+2` of `Λ[n+2, n+2]` different from `a`. -/
def jOf (a : Fin (n + 3)) : Fin (n + 3) := if a = m1 then m2 else m1

theorem jOf_ne_last (a : Fin (n + 3)) : jOf a ≠ Fin.last _ := by
  unfold jOf; split_ifs; exacts [m2_ne_last, m1_ne_last]

theorem jOf_ne (a : Fin (n + 3)) : jOf a ≠ a := by
  unfold jOf; split_ifs with h
  · rw [h]; exact m2_ne_m1
  · exact Ne.symm h

/-- The vertex `a` of the horn. -/
def vtx (a : Fin (n + 3)) : (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_last a, fun _ => (jOf_ne a).symm⟩

/-- The object of `σ` at the vertex `a`. -/
def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

theorem obj_eq {d : ℕ} (t : (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

/-- The edge `a → b` of the horn. -/
def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ Fin.last _ ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

/-- The morphism `V a ⟶ V b` of `σ` on the edge `a → b`. -/
def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ Fin.last _ ∧ j ≠ a ∧ j ≠ b) :
    V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1))
    (h : k ≤ k') (hm : ∃ j, j ≠ Fin.last _ ∧ j ≠ t.1 k ∧ j ≠ t.1 k') :
    ar σ t k k' h = Arrow.mk (A σ (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 h) hm) := by
  exact (ar_eq_of σ t _ k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

theorem A_self (a : Fin (n + 3)) (hm : ∃ j, j ≠ Fin.last _ ∧ j ≠ a ∧ j ≠ a) :
    A σ a a le_rfl hm = 𝟙 _ := by
  refine arrow_eq ?_
  exact (ar_eq_A σ (vtx a) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((σ.app _ (vtx a)).map_id 0))

theorem A_comp (a b c : Fin (n + 3)) (hab : a ≤ b) (hbc : b ≤ c) (j : Fin (n + 3))
    (h0 : j ≠ Fin.last _) (ha : j ≠ a) (hb : j ≠ b) (hc : j ≠ c) :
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

theorem jOf_ne_of {a b : Fin (n + 3)} (hb : b ≠ m1) (hab : a ≤ b) : jOf a ≠ b := by
  unfold jOf; split_ifs with ha
  · subst ha
    intro h
    have h₁ : n + 1 ≤ b.val := by simpa [Fin.le_iff_val_le_val, m1] using hab
    have h₂ : b.val ≠ n + 1 := fun h' => hb (Fin.ext (by simpa [m1] using h'))
    have h₃ := congrArg Fin.val h
    simp [m2] at h₃
    omega
  · exact Ne.symm hb

theorem eq_last_of_ge {c : Fin (n + 3)} (hc : c ≠ m1) (hbc : m1 ≤ c) : c = Fin.last _ := by
  have h₁ : n + 1 ≤ c.val := by simpa [Fin.le_iff_val_le_val, m1] using hbc
  have h₂ : c.val ≠ n + 1 := fun h' => hc (Fin.ext (by simpa [m1] using h'))
  exact Fin.ext (by simp; omega)

theorem le_m1_of_ne {a : Fin (n + 3)} (ha : a ≠ Fin.last _) : a ≤ m1 := by
  have h₂ : a.val ≠ n + 2 := fun h' => ha (Fin.ext (by simpa using h'))
  rw [Fin.le_iff_val_le_val]; simp [m1]; omega

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- A strongly `P`-Cartesian morphism gives a `N(P)`-Cartesian edge of the nerve. -/
theorem isCartesianEdge_nerveMap (e : (nerve D) _⦋1⦌) (hf : IsStrongCart P e.hom) :
    IsCartesianEdge (nerveMap P) e := by
  intro n σ τ hσ sq
  obtain ⟨G, rfl⟩ := yonedaEquiv.symm.surjective τ
  have hP : ∀ {d : ℕ} (t : (Λ[n + 2, Fin.last _] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1))
      (h : k ≤ k'), Arrow.mk (P.map (ar σ t k k' h).hom) =
        Arrow.mk (G.map (homOfLE (stdSimplex.monotone_apply t.1 h))) := fun t k k' h =>
    congrArg (fun φ => Arrow.mk ((φ.app _ t : ComposableArrows E _).map (homOfLE h))) sq.w
  have PV : ∀ a, P.obj (V σ a) = G.obj a := fun a =>
    congrArg Arrow.left (hP (vtx a) 0 0 le_rfl)
  have hPA : ∀ a b hab hm, Arrow.mk (P.map (A σ a b hab hm)) =
      Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab hm
    exact (arrow_map P (ar_eq_A σ (edg a b hab hm) 0 1 (Fin.zero_le 1) hm).symm).trans
      (hP (edg a b hab hm) 0 1 (Fin.zero_le 1))
  have hm1 : m1 ≤ (Fin.last (n + 2)) := Fin.le_last _
  have hmL : ∃ j, j ≠ Fin.last _ ∧ j ≠ (m1 : Fin (n + 3)) ∧ j ≠ Fin.last _ :=
    ⟨m2, m2_ne_last, m2_ne_m1, m2_ne_last⟩
  have hAL : IsStrongCart P (A σ m1 (Fin.last _) hm1 hmL) := by
    refine hf.of_arrow ((ar_eq_A σ (edg m1 (Fin.last _) hm1 hmL) 0 1 (Fin.zero_le 1)
      hmL).symm.trans ?_)
    have he : ∀ p₁ p₂, horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
        (Fin.last (n + 2)) p₁ p₂ = edg m1 (Fin.last _) hm1 hmL := fun _ _ =>
      Subtype.ext (DFunLike.ext _ _ fun i => by fin_cases i <;> rfl)
    unfold ar
    rw [he] at hσ
    rw [hσ]
  let β : ∀ a, a ≤ (m1 : Fin (n + 3)) → (P.obj (V σ a) ⟶ P.obj (V σ m1)) := fun a ha =>
    eqToHom (PV a) ≫ G.map (homOfLE ha) ≫ eqToHom (PV m1).symm
  have hma : ∀ a : Fin (n + 3), ∃ j, j ≠ Fin.last _ ∧ j ≠ a ∧ j ≠ Fin.last _ := fun a =>
    ⟨jOf a, jOf_ne_last a, jOf_ne a, jOf_ne_last a⟩
  have hex : ∀ a (ha : a ≤ (m1 : Fin (n + 3))), ∃! h : V σ a ⟶ V σ m1,
      h ≫ A σ m1 (Fin.last _) hm1 hmL = A σ a (Fin.last _) (Fin.le_last a) (hma a) ∧
        P.map h = β a ha := by
    intro a ha
    refine hAL _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (arrow_conj _ _ _) (hPA _ _ _ _)).trans ?_
    refine Eq.trans ?_ (hPA _ _ _ _).symm
    exact congrArg Arrow.mk (G.map_comp _ _).symm
  choose H hH using hex
  let L : ∀ a b : Fin (n + 3), a ≤ b → (V σ a ⟶ V σ b) := fun a b hab =>
    if hb : b = m1 then H a (hb ▸ hab) ≫ eqToHom (congrArg (V σ) hb.symm)
    else A σ a b hab ⟨jOf a, jOf_ne_last a, jOf_ne a, jOf_ne_of hb hab⟩
  have L1 : ∀ a ha, L a m1 ha = H a ha := fun a ha => by
    simp only [L, dif_pos rfl, eqToHom_refl, Category.comp_id]
  have L2 : ∀ a b hab (hb : b ≠ m1), L a b hab =
      A σ a b hab ⟨jOf a, jOf_ne_last a, jOf_ne a, jOf_ne_of hb hab⟩ := fun a b hab hb => by
    simp only [L, dif_neg hb]
  have LA : ∀ a b hab (j : Fin (n + 3)) (hj0 : j ≠ Fin.last _) (hja : j ≠ a) (hjb : j ≠ b),
      L a b hab = A σ a b hab ⟨j, hj0, hja, hjb⟩ := by
    intro a b hab j hj0 hja hjb
    by_cases hb : b = m1
    · subst hb
      rw [L1]
      refine ((hH a hab).2 _ ⟨A_comp σ a m1 (Fin.last _) hab hm1 j hj0 hja hjb hj0,
        arrow_eq ((hPA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [L2 a b hab hb]
  have PL : ∀ a b hab, Arrow.mk (P.map (L a b hab)) = Arrow.mk (G.map (homOfLE hab)) := by
    intro a b hab
    by_cases hb : b = m1
    · subst hb
      rw [L1, (hH a hab).1.2, arrow_conj]
    · rw [L2 a b hab hb]; exact hPA _ _ _ _
  have keyL : ∀ a b (hab : a ≤ b), L a b hab ≫ A σ b (Fin.last _) (Fin.le_last b) (hma b) =
      A σ a (Fin.last _) (Fin.le_last a) (hma a) := by
    intro a b hab
    by_cases hb : b = m1
    · subst hb
      rw [L1]; exact (hH a hab).1.1
    · rw [L2 a b hab hb]
      exact A_comp σ a b (Fin.last _) hab (Fin.le_last b) (jOf a) (jOf_ne_last a) (jOf_ne a)
        (jOf_ne_of hb hab) (jOf_ne_last a)
  let l : ComposableArrows D (n + 2) :=
    { obj := V σ
      map := fun {a b} φ => L a b (leOfHom φ)
      map_id := fun a => by
        by_cases ha : a = m1
        · subst ha
          rw [L1]
          refine ((hH m1 le_rfl).2 _ ⟨Category.id_comp _, ?_⟩).symm
          simp only [β]
          erw [G.map_id]
          simp
        · rw [L2 a a le_rfl ha]; exact A_self σ a _
      map_comp := fun {a b c} φ ψ => by
        have hab := leOfHom φ
        have hbc := leOfHom ψ
        by_cases hc : c = m1
        · subst hc
          rw [L1, L1]
          refine ((hH a _).2 _ ⟨?_, ?_⟩).symm
          · rw [Category.assoc, (hH b hbc).1.1]; exact keyL a b hab
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (G.map (homOfLE hab)) (G.map (homOfLE hbc)) (PL a b hab)
              ?_).trans ?_
            · rw [← L1 b hbc]; exact PL b m1 hbc
            · exact (congrArg Arrow.mk (G.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
        · by_cases hb : b = m1
          · subst hb
            obtain rfl := eq_last_of_ge hc hbc
            rw [L2 a _ _ hc, L2 m1 _ _ hc, L1]
            exact (hH a hab).1.1.symm
          · rw [L2 a b hab hb, L2 b c hbc hc, L2 a c _ hc]
            exact (A_comp σ a b c hab hbc (jOf a) (jOf_ne_last a) (jOf_ne a)
              (jOf_ne_of hb hab) (jOf_ne_of hc (hab.trans hbc))).symm }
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

section Model

/-- `Fin∗ᵒᵖ`, as in the module's `N(Fin∗)ᵒᵖ` at universe `0`. -/
abbrev FinOp : Type := (AsSmall.{0} FinBasedSet.Skel)ᵒᵖ

/-- `AsSmall.down` for `Fin∗`, with its category fixed. -/
abbrev dn : AsSmall.{0} FinBasedSet.Skel ⥤ FinBasedSet.Skel := AsSmall.down

/-- The based map `⟨n⟩ → ⟨m⟩` of `Fin∗` named by an arrow `⟨m⟩ ⟶ ⟨n⟩` of `Fin∗ᵒᵖ`. -/
def act {m n : FinOp} (f : m ⟶ n) :
    Option (Fin (dn.obj n.unop)) → Option (Fin (dn.obj m.unop)) :=
  (dn.map f.unop).hom.hom.toFun

theorem act_none {m n : FinOp} (f : m ⟶ n) : act f none = none :=
  (dn.map f.unop).hom.hom.map_point

theorem act_comp {m n k : FinOp} (f : m ⟶ n) (g : n ⟶ k) (x) :
    act (f ≫ g) x = act f (act g x) := rfl

theorem act_id (m : FinOp) (x) : act (𝟙 m) x = x := rfl

/-- An object `(⟨n⟩, x)` of the Cartesian presentation `C^∨` of `(Bool, ∧, ⊤)`: a based set
`⟨n⟩` and an object `x ∈ Boolⁿ = χ⟨n⟩`. -/
structure BObj : Type where
  /-- The base point `⟨n⟩` of `Fin∗ᵒᵖ`. -/
  n : FinOp
  /-- The object of the fibre `Boolⁿ`. -/
  x : Fin (dn.obj n.unop) → Bool

/-- A map `(⟨m⟩, x) ⟶ (⟨n⟩, y)` of `C^∨` over `α : ⟨n⟩ → ⟨m⟩`: the (unique) fibre map
`x ⟶ χ(α)(y)`, i.e. `xⱼ ≤ ⋀_{α i = j} yᵢ` for every `j`. -/
structure BHom (X Y : BObj) : Type where
  /-- The arrow of `Fin∗ᵒᵖ` underneath. -/
  f : X.n ⟶ Y.n
  hle : ∀ (i : Fin (dn.obj Y.n.unop)) (j : Fin (dn.obj X.n.unop)),
    act f (some i) = some j → X.x j ≤ Y.x i

/-- The Grothendieck construction `C^∨ = ∫ χ` over `Fin∗ᵒᵖ` of `χ⟨n⟩ = Boolⁿ`,
`χ(α)(y)ⱼ = ⋀_{α i = j} yᵢ` (the cartesian symmetric monoidal structure on `Bool`). -/
instance : Category BObj where
  Hom := BHom
  id X := ⟨𝟙 X.n, fun i j h => by
    rw [act_id, Option.some_inj] at h; subst h; exact le_rfl⟩
  comp F G := ⟨F.f ≫ G.f, fun k j h => by
    rw [act_comp] at h
    cases hk : act G.f (some k) with
    | none => rw [hk, act_none] at h; exact absurd h (Option.some_ne_none j).symm
    | some i => rw [hk] at h; exact (BHom.hle F i j h).trans (BHom.hle G k i hk)⟩

@[ext]
theorem BObj.hom_ext {X Y : BObj} {F G : X ⟶ Y} (h : F.f = G.f) : F = G := by
  cases F; cases G; cases h; rfl

/-- The projection `C^∨ ⥤ Fin∗ᵒᵖ`. -/
def bProj : BObj ⥤ FinOp where
  obj X := X.n
  map F := F.f

/-- The constant section `⟨n⟩ ↦ (⟨n⟩, (a, …, a))`: its structure maps over the fold maps are
the diagonals `a ≤ a ∧ a` (comultiplication) and `a ≤ ⊤` (counit). -/
def constSection (a : Bool) : FinOp ⥤ BObj where
  obj m := ⟨m, fun _ => a⟩
  map f := ⟨f, fun _ _ _ => le_rfl⟩

/-- Over an inert map the constant section is strongly `bProj`-Cartesian. -/
theorem isStrongCart_constSection (a : Bool) {m n : FinOp} (f : m ⟶ n)
    (hf : FinBasedSet.IsInert (dn.map f.unop)) :
    IsStrongCart bProj ((constSection a).map f) := by
  intro z g β hβ
  change β ≫ f = g.f at hβ
  refine ⟨⟨β, fun i j h => ?_⟩, ⟨BObj.hom_ext hβ, rfl⟩, fun h' hh => BObj.hom_ext hh.2⟩
  obtain ⟨y, hy, -⟩ := hf (some i) (Option.some_ne_none i)
  cases y with
  | none => exact absurd ((act_none f).symm.trans hy) (Option.some_ne_none i).symm
  | some i' =>
    have hg : act g.f (some i') = some j := by
      rw [← hβ]
      exact (act_comp (m := z.n) (n := m) β f (some i')).trans ((congrArg (act β) hy).trans h)
    exact BHom.hle g i' j hg

/-- The Cartesian presentation `q : N(C^∨) ⟶ N(Fin∗)ᵒᵖ` of the cartesian symmetric monoidal
poset `(Bool, ∧, ⊤)`. -/
def boolPresentation : nerve BObj ⟶ nerve FinOp := nerveMap bProj

/-- The commutative coalgebra object `false` of `(Bool, ∧, ⊤)`, with its diagonal
comultiplication: the standard example that in a cartesian symmetric monoidal category every
object is a commutative coalgebra (Lurie, Elliptic Cohomology I, §3.1). -/
def boolDiagonalCoalgebra : SSet.CommCoalgebraObject.{0} boolPresentation where
  sec := nerveMap (constSection false)
  sec_proj := rfl
  map_inert e he := isCartesianEdge_nerveMap bProj _
    (isStrongCart_constSection false e.hom he)

end Model

section Vect

open MonoidalCategory Pretriangulated

variable (K : Type) [Field K]

/-- The identity shift on `Vect_K`: `h(Mod_R)` for a field-like `R` with `π_* R = K[u^{±1}]`,
`|u| = 1` (e.g. `R = 𝔽₂^{tC₂}`), where `Σ ≅ id`. -/
instance : HasShift (ModuleCat.{0} K) ℤ :=
  hasShiftMk _ ℤ
    { F := fun _ => 𝟭 _
      zero := Iso.refl _
      add := fun _ _ => Iso.refl _
      assoc_hom_app := fun _ _ _ _ => by simp
      zero_add_hom_app := fun _ _ => by simp
      add_zero_hom_app := fun _ _ => by simp }

variable {K}

theorem shift_obj (X : ModuleCat.{0} K) (n : ℤ) : X⟦n⟧ = X := rfl

theorem shift_map {X Y : ModuleCat.{0} K} (f : X ⟶ Y) (n : ℤ) : f⟦n⟧' = f := rfl

instance (n : ℤ) : (shiftFunctor (ModuleCat.{0} K) n).Additive :=
  inferInstanceAs (𝟭 (ModuleCat.{0} K)).Additive

/-- A triangle is exact at its three places. -/
def IsExactTri (T : Triangle (ModuleCat.{0} K)) : Prop :=
  Function.Exact T.mor₁.hom T.mor₂.hom ∧ Function.Exact T.mor₂.hom T.mor₃.hom ∧
    Function.Exact (T.mor₃.hom : T.obj₃ →ₗ[K] T.obj₁) T.mor₁.hom

theorem exact_of_equiv {A₁ A₂ A₃ B₁ B₂ B₃ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup A₃] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [Module K A₁]
    [Module K A₂] [Module K A₃] [Module K B₁] [Module K B₂] [Module K B₃]
    (f : A₁ →ₗ[K] A₂) (g : A₂ →ₗ[K] A₃) (f' : B₁ →ₗ[K] B₂) (g' : B₂ →ₗ[K] B₃)
    (e₁ : B₁ ≃ₗ[K] A₁) (e₂ : B₂ ≃ₗ[K] A₂) (e₃ : B₃ ≃ₗ[K] A₃)
    (h₁ : ∀ x, e₂ (f' x) = f (e₁ x)) (h₂ : ∀ x, e₃ (g' x) = g (e₂ x))
    (h : Function.Exact f g) : Function.Exact f' g' := by
  intro y
  constructor
  · intro hy
    have : g (e₂ y) = 0 := by rw [← h₂, hy, map_zero]
    obtain ⟨x, hx⟩ := (h (e₂ y)).1 this
    refine ⟨e₁.symm x, e₂.injective ?_⟩
    rw [h₁, LinearEquiv.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    apply e₃.injective
    rw [h₂, h₁, map_zero]
    exact (h _).2 ⟨_, rfl⟩

theorem exact_neg_left {A₁ A₂ A₃ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup A₃] [Module K A₁] [Module K A₂] [Module K A₃]
    (f : A₁ →ₗ[K] A₂) (g : A₂ →ₗ[K] A₃) (h : Function.Exact f g) : Function.Exact (-f) g := by
  intro y
  rw [h y]
  constructor
  · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
  · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩

theorem exact_neg_right {A₁ A₂ A₃ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup A₃] [Module K A₁] [Module K A₂] [Module K A₃]
    (f : A₁ →ₗ[K] A₂) (g : A₂ →ₗ[K] A₃) (h : Function.Exact f g) : Function.Exact f (-g) := by
  intro y
  rw [← h y]
  simp

theorem exact_of_neg_left {A₁ A₂ A₃ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup A₃] [Module K A₁] [Module K A₂] [Module K A₃]
    (f : A₁ →ₗ[K] A₂) (g : A₂ →ₗ[K] A₃) (h : Function.Exact (-f) g) : Function.Exact f g := by
  simpa using exact_neg_left (-f) g h

theorem exact_of_neg_right {A₁ A₂ A₃ : Type} [AddCommGroup A₁] [AddCommGroup A₂]
    [AddCommGroup A₃] [Module K A₁] [Module K A₂] [Module K A₃]
    (f : A₁ →ₗ[K] A₂) (g : A₂ →ₗ[K] A₃) (h : Function.Exact f (-g)) : Function.Exact f g := by
  simpa using exact_neg_right f (-g) h

theorem exists_regular {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module K V]
    [Module K W] (φ : V →ₗ[K] W) : ∃ ψ : W →ₗ[K] V, ∀ v, φ (ψ (φ v)) = φ v := by
  obtain ⟨l, hl⟩ := (LinearMap.range φ).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  obtain ⟨r, hr⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
  refine ⟨r ∘ₗ l, fun v => ?_⟩
  have h1 : l (φ v) = φ.rangeRestrict v := by
    have := LinearMap.congr_fun hl (φ.rangeRestrict v)
    simpa using this
  have h2 := LinearMap.congr_fun hr (φ.rangeRestrict v)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2 ⊢
  rw [h1]
  exact congrArg Subtype.val h2

section Cocone
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
  (f : X →ₗ[K] Y)

theorem cocone_exact₁ :
    Function.Exact f ((LinearMap.range f).mkQ.prod (0 : Y →ₗ[K] LinearMap.ker f)) := by
  intro y
  show ((LinearMap.range f).mkQ y, (0 : LinearMap.ker f)) = 0 ↔ y ∈ Set.range f
  rw [Prod.mk_eq_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  simp [LinearMap.mem_range]

theorem cocone_exact₂ :
    Function.Exact ((LinearMap.range f).mkQ.prod (0 : Y →ₗ[K] LinearMap.ker f))
      ((LinearMap.ker f).subtype ∘ₗ LinearMap.snd K _ _) := by
  rintro ⟨c, k⟩
  show (k : X) = 0 ↔ _
  constructor
  · intro hk
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    exact ⟨y, Prod.ext rfl (Subtype.ext hk.symm)⟩
  · rintro ⟨y, hy⟩
    have h2 : (0 : LinearMap.ker f) = k := congrArg Prod.snd hy
    rw [← h2]; rfl

theorem cocone_exact₃ :
    Function.Exact ((LinearMap.ker f).subtype ∘ₗ LinearMap.snd K (Y ⧸ LinearMap.range f) _) f := by
  intro x
  constructor
  · intro hx
    exact ⟨(0, ⟨x, hx⟩), rfl⟩
  · rintro ⟨⟨c, k⟩, rfl⟩
    exact k.2

end Cocone

/-- `Vect_K` with the identity shift, the exact triangles distinguished: the homotopy category
of a stable ∞-category of modules over a 1-periodic graded field. -/
instance : Pretriangulated (ModuleCat.{0} K) where
  distinguishedTriangles := {T | IsExactTri T}
  isomorphic_distinguished T₁ hT₁ T₂ e := by
    obtain ⟨h1, h2, h3⟩ := hT₁
    have c1 := fun x => ConcreteCategory.congr_hom e.hom.comm₁ x
    have c2 := fun x => ConcreteCategory.congr_hom e.hom.comm₂ x
    have c3 := fun x => ConcreteCategory.congr_hom e.hom.comm₃ x
    refine ⟨exact_of_equiv T₁.mor₁.hom T₁.mor₂.hom T₂.mor₁.hom T₂.mor₂.hom
      (Triangle.π₁.mapIso e).toLinearEquiv (Triangle.π₂.mapIso e).toLinearEquiv
      (Triangle.π₃.mapIso e).toLinearEquiv (fun x => c1 x) (fun x => c2 x) h1,
      exact_of_equiv T₁.mor₂.hom (T₁.mor₃.hom : T₁.obj₃ →ₗ[K] T₁.obj₁) T₂.mor₂.hom
      (T₂.mor₃.hom : T₂.obj₃ →ₗ[K] T₂.obj₁) (Triangle.π₂.mapIso e).toLinearEquiv
      (Triangle.π₃.mapIso e).toLinearEquiv (Triangle.π₁.mapIso e).toLinearEquiv
      (fun x => c2 x) (fun x => c3 x) h2,
      exact_of_equiv (T₁.mor₃.hom : T₁.obj₃ →ₗ[K] T₁.obj₁) T₁.mor₁.hom
      (T₂.mor₃.hom : T₂.obj₃ →ₗ[K] T₂.obj₁) T₂.mor₁.hom (Triangle.π₃.mapIso e).toLinearEquiv
      (Triangle.π₁.mapIso e).toLinearEquiv (Triangle.π₂.mapIso e).toLinearEquiv
      (fun x => c3 x) (fun x => c1 x) h3⟩
  contractible_distinguished X := by
    refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
    · simp only [contractibleTriangle_mor₂]
      exact ⟨fun _ => ⟨y, rfl⟩, fun _ => rfl⟩
    · have : y = 0 := (ModuleCat.isZero_of_iff_subsingleton.1
        (isZero_zero (ModuleCat.{0} K))).elim _ _
      subst this
      exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩
    · exact ⟨fun hy => ⟨0, by rw [map_zero]; exact hy.symm⟩, fun ⟨x, hx⟩ => by
        subst hx; rfl⟩
  distinguished_cocone_triangle {X Y} f :=
    ⟨ModuleCat.of K ((Y ⧸ LinearMap.range f.hom) × LinearMap.ker f.hom),
      ModuleCat.ofHom ((LinearMap.range f.hom).mkQ.prod 0),
      ModuleCat.ofHom ((LinearMap.ker f.hom).subtype ∘ₗ LinearMap.snd _ _ _),
      cocone_exact₁ f.hom, cocone_exact₂ f.hom, cocone_exact₃ f.hom⟩
  rotate_distinguished_triangle T := by
    change IsExactTri T ↔ IsExactTri (Triangle.mk T.mor₂ T.mor₃ _)
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, exact_neg_right (T.mor₃.hom : T.obj₃ →ₗ[K] T.obj₁) T.mor₁.hom h3,
        exact_neg_left T.mor₁.hom T.mor₂.hom h1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨exact_of_neg_left T.mor₁.hom T.mor₂.hom h3, h1,
        exact_of_neg_right (T.mor₃.hom : T.obj₃ →ₗ[K] T.obj₁) T.mor₁.hom h2⟩
  complete_distinguished_triangle_morphism T₁ T₂ hT₁ hT₂ a b comm := by
    obtain ⟨e₁, e₂, e₃⟩ := hT₁
    obtain ⟨f₁, f₂, f₃⟩ := hT₂
    obtain ⟨r, hr⟩ := exists_regular T₁.mor₂.hom
    obtain ⟨s, hs⟩ := exists_regular (T₂.mor₃.hom : T₂.obj₃ →ₗ[K] T₂.obj₁)
    have cm := fun x => ConcreteCategory.congr_hom comm x
    simp only [ConcreteCategory.comp_apply] at cm
    let c : T₁.obj₃ →ₗ[K] T₂.obj₃ := T₂.mor₂.hom ∘ₗ b.hom ∘ₗ r +
      s ∘ₗ a.hom ∘ₗ (T₁.mor₃.hom : T₁.obj₃ →ₗ[K] T₁.obj₁)
    refine ⟨ModuleCat.ofHom c, ?_, ?_⟩
    · ext y
      change T₂.mor₂ (b (r (T₁.mor₂ y))) + s (a (T₁.mor₃ (T₁.mor₂ y))) = T₂.mor₂ (b y)
      have h0 : T₁.mor₃ (T₁.mor₂ y) = 0 := (e₂ _).2 ⟨y, rfl⟩
      rw [show (T₁.mor₃ (T₁.mor₂ y) : T₁.obj₁) = 0 from h0, map_zero, map_zero, add_zero]
      have hd : T₁.mor₂ (r (T₁.mor₂ y) - y) = 0 := by
        rw [map_sub, hr, sub_self]
      obtain ⟨x, hx⟩ := (e₁ _).1 hd
      have : T₂.mor₂ (b (r (T₁.mor₂ y) - y)) = 0 := by
        rw [← hx, cm]; exact (f₁ _).2 ⟨_, rfl⟩
      rw [map_sub, map_sub, sub_eq_zero] at this
      exact this
    · ext z
      change a (T₁.mor₃ z) = T₂.mor₃ (T₂.mor₂ (b (r z)) + s (a (T₁.mor₃ z)))
      rw [map_add, (f₂ _).2 ⟨_, rfl⟩, zero_add]
      have hk : T₂.mor₁ (a (T₁.mor₃ z)) = 0 := by
        rw [← cm, (e₃ _).2 ⟨z, rfl⟩, map_zero]
      obtain ⟨w, hw⟩ := (f₃ _).1 hk
      rw [← hw]
      exact (hs w).symm

section Rigid

/-- The images of the coprojections span a coproduct in `Vect_K`. -/
theorem iSup_range_ι {J : Type} (f : J → ModuleCat.{0} K) [HasCoproduct f] :
    ⨆ j, LinearMap.range (Sigma.ι f j).hom = ⊤ := by
  let P : ModuleCat.{0} K := ∐ f
  let N : Submodule K P := ⨆ j, LinearMap.range (Sigma.ι f j).hom
  have hq : (ModuleCat.ofHom N.mkQ : P ⟶ ModuleCat.of K (P ⧸ N)) = 0 := by
    refine Sigma.hom_ext _ _ fun j => ?_
    ext v
    change N.mkQ ((Sigma.ι f j).hom v) = 0
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem j ⟨v, rfl⟩)
  rw [eq_top_iff]
  intro v _
  have h := ConcreteCategory.congr_hom hq v
  change N.mkQ v = 0 at h
  exact (Submodule.Quotient.mk_eq_zero _).1 h

/-- A finite-dimensional vector space is compact. -/
theorem compact_of_finite (x : ModuleCat.{0} K) [Module.Finite K x] :
    IsCoproductCompact.{0} x := by
  intro J f _ φ
  classical
  let b := Module.finBasis K x
  have hS : ∀ i, ∃ S : Finset J, φ (b i) ∈ ⨆ j ∈ S, LinearMap.range (Sigma.ι f j).hom :=
    fun i => Submodule.mem_iSup_iff_exists_finset.1 (by rw [iSup_range_ι]; trivial)
  choose S hS using hS
  let T := Finset.univ.biUnion S
  let π : ∀ j, ∐ f ⟶ f j := fun j =>
    Sigma.desc fun k => if h : k = j then eqToHom (congrArg f h) else 0
  let E : ∐ f ⟶ ∐ f := ∑ j ∈ T, π j ≫ Sigma.ι f j
  have hιE : ∀ j ∈ T, Sigma.ι f j ≫ E = Sigma.ι f j := by
    intro j hj
    simp only [E, Preadditive.comp_sum]
    rw [Finset.sum_eq_single j]
    · simp [π]
    · intro k _ hk
      simp [π, Ne.symm hk]
    · intro h; exact absurd hj h
  have key : (⨆ j ∈ T, LinearMap.range (Sigma.ι f j).hom) ≤ LinearMap.eqLocus E.hom LinearMap.id :=
    iSup₂_le fun j hj => by
      rintro _ ⟨u, rfl⟩
      exact ConcreteCategory.congr_hom (hιE j hj) u
  refine ⟨T, fun j => φ ≫ π j, ?_⟩
  have hE : φ ≫ E = φ := by
    ext : 1
    refine b.ext fun i => ?_
    change E (φ (b i)) = φ (b i)
    have hle : (⨆ j ∈ S i, LinearMap.range (Sigma.ι f j).hom) ≤
        ⨆ j ∈ T, LinearMap.range (Sigma.ι f j).hom :=
      biSup_mono fun j hj => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hj⟩
    exact key (hle (hS i))
  conv_lhs => rw [← hE]
  simp only [E, Preadditive.comp_sum, Category.assoc]

/-- A compact vector space is finite-dimensional. -/
theorem finite_of_compact (x : ModuleCat.{0} K) (hx : IsCoproductCompact.{0} x) :
    Module.Finite K x := by
  classical
  let b := Module.Basis.ofVectorSpace K x
  let f : Module.Basis.ofVectorSpaceIndex K x → ModuleCat.{0} K := fun _ => ModuleCat.of K K
  let φ : x ⟶ ∐ f := ModuleCat.ofHom (b.constr K fun i => (Sigma.ι f i).hom 1)
  obtain ⟨S, g, hg⟩ := hx _ f φ
  have hmem : ∀ i, i ∈ S := by
    intro i
    by_contra hi
    let π : ∐ f ⟶ ModuleCat.of K K := Sigma.desc fun k => if k = i then 𝟙 _ else 0
    have h1 : (φ ≫ π) (b i) = 1 := by
      change π ((b.constr K fun i => (Sigma.ι f i).hom 1) (b i)) = 1
      rw [Module.Basis.constr_basis]
      change (Sigma.ι f i ≫ π) 1 = 1
      simp [π]
    have h2 : φ ≫ π = 0 := by
      rw [hg, Preadditive.sum_comp]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      simp [π, hji]
    rw [h2] at h1
    exact zero_ne_one h1
  have : Finite (Module.Basis.ofVectorSpaceIndex K x) :=
    Set.finite_univ_iff.1 (S.finite_toSet.subset fun i _ => hmem i)
  exact Module.Finite.of_basis b

/-- The right dual `x* = Hom(x, K)` of a finite-dimensional vector space. -/
instance exactPairingDual (x : ModuleCat.{0} K) [FiniteDimensional K x] :
    ExactPairing x (ModuleCat.of K (Module.Dual K x)) where
  coevaluation' := ModuleCat.ofHom (coevaluation K x)
  evaluation' := ModuleCat.ofHom (contractLeft K x)
  coevaluation_evaluation' := by
    ext : 1
    apply contractLeft_assoc_coevaluation K x
  evaluation_coevaluation' := by
    ext : 1
    apply contractLeft_assoc_coevaluation' K x

/-- A vector space with a right dual is finite-dimensional: the zig-zag writes every `v` as
`∑ ε(yᵢ ⊗ v) • xᵢ` where `η(1) = ∑ xᵢ ⊗ yᵢ`. -/
theorem finite_of_exactPairing (x y : ModuleCat.{0} K) [ExactPairing x y] :
    Module.Finite K x := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset ((η_ x y).hom (1 : K))
  refine ⟨⟨S.image Prod.fst, ?_⟩⟩
  rw [eq_top_iff]
  intro v _
  have h := ConcreteCategory.congr_hom (ExactPairing.evaluation_coevaluation x y)
    ((1 : K) ⊗ₜ[K] v)
  have hv : v = ∑ p ∈ S, (ε_ x y).hom (p.2 ⊗ₜ v) • p.1 := by
    change (x ◁ ε_ x y) ((α_ x y x).hom ((η_ x y ▷ x) ((1 : K) ⊗ₜ[K] v))) =
      (ρ_ x).inv ((λ_ x).hom ((1 : K) ⊗ₜ[K] v)) at h
    rw [ModuleCat.MonoidalCategory.whiskerRight_apply, ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
      ModuleCat.MonoidalCategory.rightUnitor_inv_apply] at h
    change (x ◁ ε_ x y) ((α_ x y x).hom (((η_ x y).hom (1 : K)) ⊗ₜ[K] v)) = _ at h
    rw [hS, TensorProduct.sum_tmul, map_sum, map_sum] at h
    simp only [ModuleCat.MonoidalCategory.associator_hom_apply, one_smul] at h
    have h' := congrArg (ρ_ x).hom h
    simp only [map_sum] at h'
    refine ((one_smul K v).symm.trans h'.symm).trans (Finset.sum_congr rfl fun p _ => ?_)
    rfl
  rw [hv]
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp)

end Rigid

/-- Every endofunctor of `Vect_K` commutes with the identity shift, by identities. -/
abbrev idCommShift (F : ModuleCat.{0} K ⥤ ModuleCat.{0} K) : F.CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by
    apply Iso.ext; apply NatTrans.ext; funext X
    simp only [Functor.CommShift.isoZero_hom_app, ShiftMkCore.shiftFunctorZero_eq, Iso.refl_hom,
      Iso.refl_inv, NatTrans.id_app, Functor.id_obj, Functor.comp_obj, Category.comp_id]
    exact (F.map_id _).symm
  commShiftIso_add _ _ := by
    apply Iso.ext; apply NatTrans.ext; funext X
    simp only [Functor.CommShift.isoAdd_hom_app, ShiftMkCore.shiftFunctorAdd_eq, Iso.refl_hom,
      Iso.refl_inv, NatTrans.id_app, Functor.id_obj, Functor.comp_obj]
    erw [F.map_id, CategoryTheory.Functor.map_id]
    simp only [Category.id_comp]
    rfl

/-- **Model.** `Vect_K` over a field, with the identity shift, the exact triangles and `⊗_K`,
is locally rigid: it is the homotopy category of `Mod_R` for an `E∞`-ring `R` with
`π_* R = K[u^{±1}]`, `|u| = 1` (for `K = 𝔽₂`, `R = 𝔽₂^{tC₂}`); `K` is a compact generator,
`⊗` preserves sums, and compact = finite-dimensional = dualizable. -/
theorem vect_isLocallyRigid : Pretriangulated.IsLocallyRigid.{0} (ModuleCat.{0} K) where
  hasCoproducts := inferInstance
  compactlyGenerated := by
    refine ⟨PUnit, fun _ => ModuleCat.of K K, fun _ => compact_of_finite _, fun x h => ?_⟩
    rw [ModuleCat.isZero_of_iff_subsingleton]
    refine ⟨fun v w => ?_⟩
    have hv : ∀ v : x, v = 0 := fun v => by
      have := ConcreteCategory.congr_hom
        (h PUnit.unit 0 (ModuleCat.ofHom (LinearMap.toSpanSingleton K x v))) 1
      simpa using this
    rw [hv v, hv w]
  tensorLeft_preserves _ _ := inferInstance
  tensorRight_preserves _ x :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight x)
  tensorLeft_triangulated x := by
    let _ : (tensorLeft x).CommShift ℤ := idCommShift _
    refine ⟨inferInstance, ⟨fun T hT => ?_⟩⟩
    obtain ⟨h1, h2, h3⟩ := hT
    exact ⟨Module.Flat.lTensor_exact x h1, Module.Flat.lTensor_exact x h2,
      Module.Flat.lTensor_exact x h3⟩
  tensorRight_triangulated x := by
    let _ : (tensorRight x).CommShift ℤ := idCommShift _
    refine ⟨inferInstance, ⟨fun T hT => ?_⟩⟩
    obtain ⟨h1, h2, h3⟩ := hT
    exact ⟨Module.Flat.rTensor_exact x h1, Module.Flat.rTensor_exact x h2,
      Module.Flat.rTensor_exact x h3⟩
  compact_iff_dualizable x := by
    constructor
    · intro hx
      have : FiniteDimensional K x := finite_of_compact x hx
      have : HasRightDual x := ⟨ModuleCat.of K (Module.Dual K x)⟩
      exact ⟨⟨inferInstance⟩, ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩⟩
    · rintro ⟨⟨h⟩, -⟩
      have := finite_of_exactPairing x h.rightDual
      exact compact_of_finite x

/-- **Model.** `Vect_{𝔽₂}` with `Σ = id`: the homotopy category of `Mod_{𝔽₂^{tC₂}}`. -/
theorem vectF2_isLocallyRigid :
    Pretriangulated.IsLocallyRigid.{0} (ModuleCat.{0} (ZMod 2)) :=
  vect_isLocallyRigid

end Vect

section Unit

open MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

/-- A locally rigid category has a compact unit, because the unit is dualizable. So it does not
suffice that every compact object is dualizable. -/
theorem isCoproductCompact_tensorUnit (h : Pretriangulated.IsLocallyRigid.{w} C) :
    IsCoproductCompact.{w} (𝟙_ C) :=
  (h.compact_iff_dualizable _).2 ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- When the unit is compact and tensoring from the left is exact and preserves coproducts, every
object with a left dual is compact. -/
theorem isCoproductCompact_of_hasLeftDual (hC : HasCoproducts.{w} C)
    (hp : ∀ (J : Type w) (x : C), PreservesColimitsOfShape (Discrete J) (tensorLeft x))
    (ht : ∀ x : C, ∃ _ : (tensorLeft x).CommShift ℤ, (tensorLeft x).IsTriangulated)
    (h1 : IsCoproductCompact.{w} (𝟙_ C)) (x : C) [HasLeftDual x] : IsCoproductCompact.{w} x := by
  intro J f _ φ
  obtain ⟨_, _⟩ := ht x
  have := hp J (ᘁx)
  have := hC J
  let adj := tensorLeftAdjunction (ᘁx) x
  let i := PreservesCoproduct.iso (tensorLeft (ᘁx)) f
  obtain ⟨S, g, hg⟩ := h1 J (fun j => (tensorLeft (ᘁx)).obj (f j))
    (adj.homAddEquiv (𝟙_ C) (∐ f) ((ρ_ x).hom ≫ φ) ≫ i.hom)
  refine ⟨S, fun j => (ρ_ x).inv ≫ (adj.homAddEquiv _ _).symm (g j), ?_⟩
  have hι (j : J) : Sigma.ι (fun j => (tensorLeft (ᘁx)).obj (f j)) j ≫ i.inv =
      (tensorLeft (ᘁx)).map (Sigma.ι f j) := by
    rw [PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]
  rw [← Iso.eq_comp_inv, Preadditive.sum_comp, ← AddEquiv.eq_symm_apply, map_sum] at hg
  rw [← Iso.inv_hom_id_assoc (ρ_ x) φ, hg, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, hι]
  exact congrArg _ (adj.homEquiv_naturality_right_symm _ _)

end Unit

end HT.Witnesses.AlgebraicTopology.Quasicategory.Coalgebra
