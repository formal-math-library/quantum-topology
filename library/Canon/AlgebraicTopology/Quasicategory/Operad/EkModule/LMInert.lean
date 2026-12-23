import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.Tied
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
/-!
# Inert edges of the operad of left modules

A strongly cocartesian morphism of a category gives a cocartesian edge of its nerve. So the edges of
the operad of left modules that lie over inert maps of finite pointed sets are cocartesian.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet.LMCocartesian

section Arrows
variable {D : Type} [Category.{0} D]

/-- Conjugating a morphism by `eqToHom`s does not change its arrow.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem arrow_conj {X Y X' Y' : D} (f : X ⟶ Y) (p : X' = X) (q : Y = Y') :
    Arrow.mk (eqToHom p ≫ f ≫ eqToHom q) = Arrow.mk f := by
  subst p q; simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Equal arrows compose to equal arrows.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem arrow_comp {X₀ X₁ X₂ Y₀ Y₁ Y₂ : D} (f : X₀ ⟶ X₁) (g : X₁ ⟶ X₂) (u : Y₀ ⟶ Y₁)
    (v : Y₁ ⟶ Y₂) (hf : Arrow.mk f = Arrow.mk u) (hg : Arrow.mk g = Arrow.mk v) :
    Arrow.mk (f ≫ g) = Arrow.mk (u ≫ v) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 hf
  obtain ⟨_, rfl, h₂⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h h₂
  rw [h, h₂]

/-- A functor carries equal arrows to equal arrows.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem arrow_map {E : Type} [Category.{0} E] (P : D ⥤ E) {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) : Arrow.mk (P.map f) = Arrow.mk (P.map g) := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [h]

/-- Two morphisms with the same ends and equal arrows are equal.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem arrow_eq {X Y : D} {f g : X ⟶ Y} (h : Arrow.mk f = Arrow.mk g) : f = g :=
  (Arrow.mk_inj _ _).1 h

end Arrows

/-- Mathlib's strongly coCartesian morphisms, unpacked: `f : x ⟶ y` is strongly coCartesian for
`P` (over `P.map f`) exactly when every `g : x ⟶ z` with a factorisation `P f ≫ β = P g` factors
uniquely as `f ≫ h` with `P h = β`.

See more: No printed source; Mathlib form `CategoryTheory.Functor.IsStronglyCocartesian`, tied by
`isStronglyCocartesian_iff`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isStronglyCocartesian_iff {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)
    {x y : D} (f : x ⟶ y) :
    P.IsStronglyCocartesian (P.map f) f ↔
      ∀ {z : D} (g : x ⟶ z) (β : P.obj y ⟶ P.obj z), P.map f ≫ β = P.map g →
        ∃! h : y ⟶ z, f ≫ h = g ∧ P.map h = β := by
  have hl : ∀ {a b : D} (β : P.obj a ⟶ P.obj b) (h : a ⟶ b), P.IsHomLift β h ↔ P.map h = β :=
    fun β h => ⟨fun _ => (IsHomLift.eq_of_isHomLift P β h).symm,
      fun e => e ▸ inferInstance⟩
  constructor
  · intro hf z g β hβ
    have : P.IsHomLift (P.map f ≫ β) g := (hl _ g).2 hβ.symm
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ := hf.universal_property' β g
    exact ⟨χ, ⟨h₂, (hl β χ).1 h₁⟩, fun χ' ⟨e₁, e₂⟩ => hu χ' ⟨(hl β χ').2 e₂, e₁⟩⟩
  · intro H
    refine ⟨fun {z} β g _ => ?_⟩
    obtain ⟨χ, ⟨h₁, h₂⟩, hu⟩ :=
      H g β (IsHomLift.eq_of_isHomLift P (P.map f ≫ β) g)
    exact ⟨χ, ⟨(hl β χ).2 h₂, h₁⟩, fun χ' ⟨e₁, e₂⟩ => hu χ' ⟨e₂, (hl β χ').1 e₁⟩⟩

/-- Being strongly coCartesian (over its own image) depends only on the arrow.

See more: No printed source; Mathlib form `CategoryTheory.Functor.IsStronglyCocartesian`, tied by
`isStronglyCocartesian_iff`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isStronglyCocartesian_of_arrow {D E : Type} [Category.{0} D] [Category.{0} E]
    {P : D ⥤ E} {x y x' y' : D} {f : x ⟶ y} {f' : x' ⟶ y'}
    (hf : P.IsStronglyCocartesian (P.map f) f) (h : Arrow.mk f' = Arrow.mk f) :
    P.IsStronglyCocartesian (P.map f') f' := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  subst h; exact hf

section Horn
variable {D E : Type} [Category.{0} D] [Category.{0} E] {n : ℕ}

/-- The simplex of `Λ[n+2, 0]` given by `g : [d] → [n+2]`, which misses a vertex `j ≠ 0`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def hs {d : ℕ} (g : ⦋d⦌ ⟶ ⦋n + 2⦌) (h : ∃ j, j ≠ 0 ∧ ∀ k, g.toOrderHom k ≠ j) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌ :=
  ⟨stdSimplex.objMk g.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨j, hj, hk⟩ := h
    exact ⟨j, hj, fun ⟨k, hk'⟩ => hk k hk'⟩⟩

variable (σ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve D)

/-- The arrow `k → k'` of the horn `σ` on a horn simplex `t`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def ar {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k') :
    Arrow D :=
  Arrow.mk ((σ.app _ t).map (homOfLE h))

/-- The arrow of `σ` on a face of `t` is the arrow of `σ` on `t` at the image vertices.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem ar_map {d d' : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (g : ⦋d'⦌ ⟶ ⦋d⦌)
    (k k' : Fin (d' + 1)) (h : k ≤ k') :
    ar σ ((Λ[n + 2, 0] : SSet.{0}).map g.op t) k k' h =
      ar σ t (g.toOrderHom k) (g.toOrderHom k') (g.toOrderHom.monotone h) := by
  unfold ar; rw [NatTrans.naturality_apply]; rfl

/-- The arrow of `σ` between two vertices does not depend on the horn simplex carrying it.

See more: No printed source; auxiliary to `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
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

/-- `1 ≠ 0` in `Fin (n + 3)`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun h => by
  simpa only [Fin.coe_ofNat_eq_mod, Nat.one_mod, Nat.zero_mod, one_ne_zero] using congrArg Fin.val h

/-- `2 ≠ 0` in `Fin (n + 3)`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, OfNat.ofNat_ne_zero] at this

/-- `1 ≠ 2` in `Fin (n + 3)`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h
  rw [Fin.val_two] at this
  simp only [Fin.coe_ofNat_eq_mod, Nat.one_mod, OfNat.one_ne_ofNat] at this

/-- A vertex of `Δ[n+2]` other than `0` and other than `b`: `2` if `b = 1`, else `1`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def jOf (b : Fin (n + 3)) : Fin (n + 3) := if b = 1 then 2 else 1

/-- The vertex `jOf b` is not `0`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem jOf_ne_zero (b : Fin (n + 3)) : jOf b ≠ 0 := by
  unfold jOf; split_ifs; exacts [two_ne_zero', one_ne_zero']

/-- The vertex `jOf b` is not `b`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem jOf_ne (b : Fin (n + 3)) : jOf b ≠ b := by
  unfold jOf; split_ifs with h
  · rw [h]; exact one_ne_two'.symm
  · exact Ne.symm h

/-- The vertex `a` of the horn `Λ[n+2, 0]`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def vtx (a : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ a) ⟨jOf a, jOf_ne_zero a, fun _ => (jOf_ne a).symm⟩

/-- The object of `D` that the horn `σ` puts at the vertex `a`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def V (a : Fin (n + 3)) : D := (σ.app _ (vtx a)).obj 0

/-- The object of `σ` at the vertex `k` of a horn simplex `t` is the object at `t k`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem obj_eq {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k : Fin (d + 1)) :
    (σ.app _ t).obj k = V σ (t.1 k) :=
  congrArg Arrow.left (ar_eq_of σ t (vtx (t.1 k)) k k le_rfl 0 0 le_rfl rfl rfl)

/-- The edge `a → b` of the horn `Λ[n+2, 0]`, given a vertex `j ≠ 0` off it.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def edg (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe a b hab) (by
    obtain ⟨j, h0, ha, hb⟩ := hm
    exact ⟨j, h0, fun k => by fin_cases k; exacts [ha.symm, hb.symm]⟩)

/-- The morphism `V a ⟶ V b` that the horn `σ` puts on the edge `a → b`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def A (a b : Fin (n + 3)) (hab : a ≤ b) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ b) : V σ a ⟶ V σ b :=
  eqToHom (obj_eq σ (edg a b hab hm) 0).symm ≫
    (σ.app _ (edg a b hab hm)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq σ (edg a b hab hm) 1)

/-- The arrow of `σ` on a horn simplex is the morphism `A` between the image vertices.

See more: No printed source; used for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem ar_eq_A {d : ℕ} (t : (Λ[n + 2, 0] : SSet.{0}) _⦋d⦌) (k k' : Fin (d + 1)) (h : k ≤ k')
    (hm : ∃ j, j ≠ 0 ∧ j ≠ t.1 k ∧ j ≠ t.1 k') :
    ar σ t k k' h = Arrow.mk (A σ (t.1 k) (t.1 k') (stdSimplex.monotone_apply t.1 h) hm) := by
  exact (ar_eq_of σ t _ k k' h 0 1 (Fin.zero_le 1) rfl rfl).trans (arrow_conj _ _ _).symm

/-- `A a a` is the identity.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem A_self (a : Fin (n + 3)) (hm : ∃ j, j ≠ 0 ∧ j ≠ a ∧ j ≠ a) :
    A σ a a le_rfl hm = 𝟙 _ := by
  refine arrow_eq ?_
  exact (ar_eq_A σ (vtx a) 0 0 le_rfl hm).symm.trans
    (congrArg Arrow.mk ((σ.app _ (vtx a)).map_id 0))

/-- `A a b ≫ A b c = A a c` whenever a vertex `j ≠ 0` lies off `a, b, c`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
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

/-- If `a ≠ 1` and `a ≤ b`, the vertex `jOf b` is not `a`.

See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem jOf_ne_of {a b : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ b) : jOf b ≠ a := by
  unfold jOf; split_ifs with hb
  · subst hb
    intro h
    have h₁ : a.val ≤ 1 := by simpa only [Fin.le_iff_val_le_val, Fin.coe_ofNat_eq_mod,
        Nat.one_mod] using hab
    have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa only [Fin.coe_ofNat_eq_mod,
        Nat.one_mod] using h'))
    have h₃ := congrArg Fin.val h
    rw [Fin.val_two] at h₃
    omega
  · exact Ne.symm ha

/-- A vertex `a ≤ 1` with `a ≠ 1` is `0`.
See more: No printed source; plumbing for `isCocartesianEdge_nerveMap`.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem eq_zero_of_le_one {a : Fin (n + 3)} (ha : a ≠ 1) (hab : a ≤ 1) : a = 0 := by
  have h₁ : a.val ≤ 1 := by simpa only [Fin.le_iff_val_le_val, Fin.coe_ofNat_eq_mod,
      Nat.one_mod] using hab
  have h₂ : a.val ≠ 1 := fun h' => ha (Fin.ext (by simpa only [Fin.coe_ofNat_eq_mod,
      Nat.one_mod] using h'))
  exact Fin.ext (by rw [Fin.val_zero]; omega)

end Horn

section Lift
variable {D E : Type} [Category.{0} D] [Category.{0} E] (P : D ⥤ E)

/-- A strongly `P`-coCartesian morphism `f` gives a `N(P)`-coCartesian edge of the nerve: every
left horn `Λ[n+2, 0] → N(D)` with first edge `f`, over an `(n+2)`-simplex of `N(E)`, fills.

See more: Lurie, Higher Algebra, Definition 4.2.1.7 and Example 2.1.1.21, pdf pp. 506, 176.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_nerveMap {x y : D} (f : x ⟶ y)
    (hf : P.IsStronglyCocartesian (P.map f) f) :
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
  have hA01 : P.IsStronglyCocartesian (P.map (A σ 0 1 (Fin.zero_le 1) hm01))
      (A σ 0 1 (Fin.zero_le 1) hm01) := by
    refine isStronglyCocartesian_of_arrow hf
      ((ar_eq_A σ (edg 0 1 (Fin.zero_le 1) hm01) 0 1 (Fin.zero_le 1) hm01).symm.trans ?_)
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
    refine (isStronglyCocartesian_iff P _).1 hA01 _ _ (arrow_eq ?_)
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
          simp only [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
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
            rw [CategoryTheory.Functor.map_comp]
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

/-- A coCartesian edge of `p : X ⟶ Y` stays coCartesian for `uliftFunctor.map p` (the nerves in
`SSet.{0}` lifted by `ULift`, as `lmNerve`, `assNerve`, `finPointedNerve` are built).

See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_uliftMap {X Y : SSet.{0}} (p : X ⟶ Y) (e : X _⦋1⦌)
    (he : IsCocartesianEdge p e) :
    IsCocartesianEdge (uliftFunctor.{0}.map p) (ULift.up e) := by
  intro n σ τ hσ sq
  let dX : uliftFunctor.{0}.obj X ⟶ X := { app _ := TypeCat.ofHom ULift.down }
  let dY : uliftFunctor.{0}.obj Y ⟶ Y := { app _ := TypeCat.ofHom ULift.down }
  let uX : X ⟶ uliftFunctor.{0}.obj X := { app _ := TypeCat.ofHom ULift.up }
  have hdu : dX ≫ uX = 𝟙 _ := rfl
  obtain ⟨⟨l⟩⟩ := he n (σ ≫ dX) (τ ≫ dY) (by
    show ULift.down (σ.app _ _) = e
    rw [hσ]) ⟨by
      have w := sq.w
      change σ ≫ dX ≫ p = Λ[n + 2, 0].ι ≫ τ ≫ dY
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ dY) w⟩
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk (l.l ≫ uX)
    (by rw [← Category.assoc, l.fac_left, Category.assoc, hdu, Category.comp_id])
    (by
      let uY : Y ⟶ uliftFunctor.{0}.obj Y := { app _ := TypeCat.ofHom ULift.up }
      have hY : dY ≫ uY = 𝟙 _ := rfl
      have hp : uX ≫ uliftFunctor.{0}.map p = p ≫ uY := rfl
      rw [Category.assoc, hp, ← Category.assoc, l.fac_right, Category.assoc, hY,
        Category.comp_id]))

section LMInert

/-- A based map `⟨m⟩ → ⟨n⟩` that is inert has a section `s` of its fibres over `j ≠ ∗`.

See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem exists_inert_section {m n : ℕ} (g : FinPointed.of m ⟶ FinPointed.of n)
    (hg : FinPointed.inert g) :
    ∃ s : Fin n → Fin m, ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j := by
  have hne : ∀ j, ∃ a : Fin m, g.hom.toFun (some a) = some j := fun j => by
    obtain ⟨a, ha, -⟩ := hg j
    cases a with
    | none => exact absurd (g.hom.map_point.symm.trans ha) (by simp only [reduceCtorEq,
        not_false_eq_true])
    | some a => exact ⟨a, ha⟩
  choose s hs using hne
  refine ⟨s, fun a j => ⟨fun h => ?_, fun h => h ▸ hs j⟩⟩
  obtain ⟨_, -, hu⟩ := hg j
  exact Option.some_injective _ ((hu (some a) h).trans (hu (some (s j)) (hs j)).symm)

/-- A map of `Assoc⊗` whose fibres over `j ≠ ∗` are the single points `s j` has the fibres `[s j]`.

See more: Lurie, Higher Algebra, Definition 4.2.1.7, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem fibre_eq_singleton {m n : ℕ} (φ : Ass.Hom m n) (s : Fin n → Fin m)
    (hs : ∀ a j, φ.toFinPointed.hom.toFun (some a) = some j ↔ a = s j) (j : Fin n) :
    φ.fibre j = [s j] := by
  have hmem : ∀ l, l ∈ φ.fibre j ↔ l ∈ [s j] := fun l => by
    rw [φ.mem_fibre, hs, List.mem_singleton]
  exact List.perm_singleton.1
    ((List.perm_ext_iff_of_nodup (φ.nodup j) (List.nodup_singleton _)).2 hmem)

/-- A map of `LM⊗` over an inert map of `Fin∗` keeps colours: the colour of `j` in the target is
the colour of its one preimage `s j`.

See more: Lurie, Higher Algebra, Notation 4.2.1.6, pdf p. 506.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem col_eq_of_section {x y : LM} (f : x ⟶ y) (s : Fin y.n → Fin x.n)
    (hs : ∀ a j, f.toAss.toFinPointed.hom.toFun (some a) = some j ↔ a = s j) (j : Fin y.n) :
    y.col j = x.col (s j) := by
  obtain ⟨K, hK⟩ := f.coloring j
  rw [fibre_eq_singleton f.toAss s hs j, List.map_singleton] at hK
  cases hy : y.col j <;> rw [hy] at hK <;> rcases K with _ | _ | K <;>
    simp_all [List.replicate_succ]

/-- A map of `LM⊗` whose image in `Fin∗` is inert is strongly coCartesian for
`LM⊗ → Assoc⊗ → Fin∗`: a map `g : x ⟶ z` of `LM⊗` whose map of `Fin∗` factors through that of `f`
by `β` factors uniquely as `f ≫ h` with `h` over `β`.

See more: Lurie, Higher Algebra, Definition 4.2.1.7 and Example 2.1.1.21, pdf pp. 506, 176.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isStronglyCocartesian_of_inert {x y : LM} (f : x ⟶ y)
    (hf : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f)) :
    (LM.toAss ⋙ Ass.toFinPointed).IsStronglyCocartesian
      ((LM.toAss ⋙ Ass.toFinPointed).map f) f := by
  obtain ⟨s, hs⟩ := exists_inert_section (m := x.n) (n := y.n) f.toAss.toFinPointed hf
  refine (isStronglyCocartesian_iff _ f).2 fun {z} g β hβ => ?_
  have hβ' : ∀ a, g.toAss.toFinPointed.hom.toFun a =
      β.hom.toFun (f.toAss.toFinPointed.hom.toFun a) := fun a =>
    (congrArg (fun φ : FinPointed.of x.n ⟶ _ => φ.hom.toFun a) hβ).symm
  have hnone : ∀ k, ∀ a ∈ g.toAss.fibre k, f.toAss.toFinPointed.hom.toFun (some a) ≠ none :=
    fun k a ha h => by
      have := (g.toAss.mem_fibre a k).1 ha
      rw [hβ', h] at this
      exact absurd (β.hom.map_point.symm.trans this)
        (by simp only [reduceCtorEq, not_false_eq_true])
  have hflat : ∀ (l : List (Fin x.n)), (∀ a ∈ l, f.toAss.toFinPointed.hom.toFun (some a) ≠ none) →
      (l.filterMap fun a => f.toAss.toFinPointed.hom.toFun (some a)).flatMap
        f.toAss.fibre = l := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hl a (List.mem_cons_self ..))
      rw [List.filterMap_cons_some (f := fun a => f.toAss.toFinPointed.hom.toFun (some a)) hj,
        List.flatMap_cons, ih fun b hb => hl b (List.mem_cons_of_mem _ hb),
        fibre_eq_singleton f.toAss s hs j, ← (hs a j).1 hj]
      rfl
  let hA : Ass.Hom y.n z.n :=
    { toFinPointed := β
      fibre k := (g.toAss.fibre k).filterMap fun a => f.toAss.toFinPointed.hom.toFun (some a)
      nodup k := (g.toAss.nodup k).filterMap fun a a' j ha ha' =>
        ((hs a j).1 ha).trans ((hs a' j).1 ha').symm
      mem_fibre j k := by
        rw [List.mem_filterMap]
        constructor
        · rintro ⟨a, ha, hj⟩
          have := (g.toAss.mem_fibre a k).1 ha
          rwa [hβ', hj] at this
        · intro hk
          refine ⟨s j, (g.toAss.mem_fibre _ _).2 ?_, (hs _ _).2 rfl⟩
          rw [hβ', (hs _ _).2 rfl, hk] }
  have hcol : ∀ k, (hA.fibre k).map y.col = (g.toAss.fibre k).map x.col := fun k => by
    change ((g.toAss.fibre k).filterMap _).map y.col = _
    rw [List.map_filterMap, ← List.filterMap_eq_map]
    refine List.filterMap_congr fun a ha => ?_
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hnone k a ha)
    rw [hj, Option.map_some, col_eq_of_section f s hs j, ← (hs a j).1 hj]
    rfl
  let h : y ⟶ z := ⟨hA, fun k => by
    obtain ⟨K, hK⟩ := g.coloring k
    exact ⟨K, (hcol k).trans hK⟩⟩
  refine ⟨h, ⟨LM.Hom.ext (Ass.Hom.ext hβ (funext fun k => hflat _ (hnone k))), rfl⟩, ?_⟩
  rintro h₁ ⟨hc, hP⟩
  have hf' : ∀ k, (h₁.toAss.fibre k).flatMap f.toAss.fibre = g.toAss.fibre k := fun k =>
    congrArg (fun φ : x ⟶ z => φ.toAss.fibre k) hc
  refine LM.Hom.ext (Ass.Hom.ext hP (funext fun k => ?_))
  change h₁.toAss.fibre k =
    (g.toAss.fibre k).filterMap fun a => f.toAss.toFinPointed.hom.toFun (some a)
  rw [← hf' k]
  have hfib : f.toAss.fibre = fun j => [s j] := funext (fibre_eq_singleton f.toAss s hs)
  rw [hfib, ← List.map_eq_flatMap, List.filterMap_map]
  conv_lhs => rw [← List.filterMap_some (l := h₁.toAss.fibre k)]
  exact List.filterMap_congr fun j _ => ((hs _ _).2 rfl).symm

/-- The edge `lmEdge f` of `N(LM⊗)` of a map `f` of `LM⊗` over an inert map of `Fin∗` is
`N(LM⊗) → N(Fin∗)`-coCartesian.

See more: Lurie, Higher Algebra, Definition 4.2.1.7 and Example 2.1.1.21, pdf pp. 506, 176.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_lmEdge {x y : LM} (f : x ⟶ y)
    (hf : FinPointed.inert ((LM.toAss ⋙ Ass.toFinPointed).map f)) :
    IsCocartesianEdge lmProj.{0} (lmEdge f) := by
  have h := isCocartesianEdge_uliftMap _ _
    (isCocartesianEdge_nerveMap _ f (isStronglyCocartesian_of_inert f hf))
  exact h

/-- Every edge of `N(LM⊗)` whose image in `Fin∗` is inert is `N(LM⊗) → N(Fin∗)`-coCartesian.

See more: Lurie, Higher Algebra, Definition 4.2.1.7 and Example 2.1.1.21, pdf pp. 506, 176.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isCocartesianEdge_lmProj (e : lmNerve.{0} _⦋1⦌)
    (he : FinPointed.inert (lmProj.{0}.app _ e).down.hom) :
    IsCocartesianEdge lmProj.{0} e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCocartesianEdge_lmEdge f he

/-- An edge of `N(LM⊗)` is inert (over an inert map of `Fin∗` and coCartesian) exactly when its
image in `Fin∗` is inert.

See more: Lurie, Higher Algebra, Definition 4.2.1.7 and Example 2.1.1.21, pdf pp. 506, 176.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertOver_lmProj_iff (e : lmNerve.{0} _⦋1⦌) :
    IsInertOver lmProj.{0} e ↔ FinPointed.inert (lmProj.{0}.app _ e).down.hom :=
  ⟨fun h => h.1, fun h => ⟨h, isCocartesianEdge_lmProj e h⟩⟩

/-- A morphism of `Assoc²` (with the print's `Cut`, `φ : Assoc² → Assoc⊗ ⊆ LM⊗`) is inert exactly
when its image in `Fin∗` is inert.

See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isInertVia_assocSqToLM_iff {E : SSet.{0}} (e : E ⟶ assNerve.{0})
    (f : (assocSq cutNerve.{0} e) _⦋1⦌) :
    IsInertVia (assocSqToLM e) lmProj f ↔
      FinPointed.inert (lmProj.{0}.app _ ((assocSqToLM e).app _ f)).down.hom :=
  isInertOver_lmProj_iff _

end LMInert

end SSet.LMCocartesian
