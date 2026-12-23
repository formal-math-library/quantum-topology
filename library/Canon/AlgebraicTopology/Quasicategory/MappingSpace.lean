import Canon.AlgebraicTopology.Quasicategory.Comma
/-!
# Mapping spaces of simplicial sets

The left and the right mapping space of two vertices of a simplicial set, the simplicial sets with
two chosen vertices, and the cosimplicial objects that represent the mapping spaces.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SimplexCategory

/-- The functor `[n] ↦ [n] ⋆ [0] = [n+1]` adjoining a new top vertex, fixed by every map.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2, before Proposition 1.2.2.3
(introducing Hom^R); Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, 2.3.5;
Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Exercise D.6.i.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2; Riehl–Verity, The comprehension
construction, arXiv:1706.10023, Definition 7.1.3.
Catalogue: ht-def-right-mapping-space-hom-r-x-x-y. -/
def addTop : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map {m n} f := mkHom
    { toFun i := Fin.lastCases (n := m.len + 1) (Fin.last (n.len + 1))
        (fun i ↦ (f.toOrderHom i).castSucc) i
      monotone' i j hij := by
        induction j using Fin.lastCases with
        | last => simp only [Fin.lastCases_last, Fin.le_last]
        | cast j =>
          induction i using Fin.lastCases with
          | last => exact absurd hij (not_le.2 (Fin.castSucc_lt_last j))
          | cast i =>
            simpa only [Fin.lastCases_castSucc, Fin.castSucc_le_castSucc_iff] using
              f.toOrderHom.monotone (by simpa only [Fin.castSucc_le_castSucc_iff] using hij) }
  map_id n := by
    ext i; induction i using Fin.lastCases <;>
      simp only [mkHom, id_toOrderHom, OrderHom.id_coe, id_eq, Hom.toOrderHom_mk,
        OrderHom.coe_mk, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last,
        Fin.val_castSucc]
  map_comp f g := by
    ext i; induction i using Fin.lastCases <;>
      simp only [mkHom, comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.val_last, Fin.val_castSucc] <;>
      dsimp only [DFunLike.coe] <;>
      simp only [OrderHom.toFun_eq_coe, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last,
        Fin.val_castSucc]

/-- The functor `[n] ↦ [0] ⋆ [n] = [n+1]` adjoining a new bottom vertex, fixed by every map.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Remark 1.2.2.5 (dual to Hom^R).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Exercise D.6.i.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2; Riehl–Verity, The comprehension
construction, arXiv:1706.10023, Definition 7.1.3.
Catalogue: ht-def-left-mapping-space-hom-l-x-x-y. -/
def addBottom : SimplexCategory ⥤ SimplexCategory where
  obj n := ⦋n.len + 1⦌
  map {m n} f := mkHom
    { toFun i := Fin.cases (n := m.len + 1) 0 (fun i ↦ (f.toOrderHom i).succ) i
      monotone' i j hij := by
        induction i using Fin.cases with
        | zero => simp only [Fin.cases_zero, Fin.zero_le]
        | succ i =>
          induction j using Fin.cases with
          | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
          | succ j =>
            simpa only [Fin.cases_succ, Fin.succ_le_succ_iff] using
              f.toOrderHom.monotone (by simpa only [Fin.succ_le_succ_iff] using hij) }
  map_id n := by
    ext i; induction i using Fin.cases <;>
      simp only [mkHom, id_toOrderHom, OrderHom.id_coe, id_eq, Hom.toOrderHom_mk,
        OrderHom.coe_mk, Fin.cases_zero, Fin.cases_succ, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        Fin.val_succ]
  map_comp f g := by
    ext i; induction i using Fin.cases <;>
      simp only [mkHom, comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.cases_zero, Fin.cases_succ, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Fin.val_succ] <;>
      dsimp only [DFunLike.coe] <;>
      simp only [OrderHom.toFun_eq_coe, Fin.cases_zero, Fin.cases_succ, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, Fin.val_succ]

/-- `addTop.map f` fixes the old vertices up to `f`: it sends `i.castSucc` to `(f i).castSucc`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2; Riehl–Verity, Cartesian
exponentiation and monadicity, arXiv:2101.09853, 2.3.5.
Catalogue: ht-def-right-mapping-space-hom-r-x-x-y. -/
@[simp]
lemma addTop_map_apply_castSucc {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (addTop.map f).toOrderHom i.castSucc = (f.toOrderHom i).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Fin (n.len + 2)) _

/-- `addTop.map f` fixes the new top vertex.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2; Riehl–Verity, Cartesian
exponentiation and monadicity, arXiv:2101.09853, 2.3.5.
Catalogue: ht-def-right-mapping-space-hom-r-x-x-y. -/
@[simp]
lemma addTop_map_apply_last {m n : SimplexCategory} (f : m ⟶ n) :
    (addTop.map f).toOrderHom (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last (motive := fun _ ↦ Fin (n.len + 2))

/-- `addBottom.map f` fixes the new bottom vertex.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2; Riehl–Verity, Cartesian
exponentiation and monadicity, arXiv:2101.09853, 2.3.5.
Catalogue: ht-def-left-mapping-space-hom-l-x-x-y. -/
@[simp]
lemma addBottom_map_apply_zero {m n : SimplexCategory} (f : m ⟶ n) :
    (addBottom.map f).toOrderHom 0 = 0 :=
  rfl

/-- `addBottom.map f` sends `i.succ` to `(f i).succ`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2; Riehl–Verity, Cartesian
exponentiation and monadicity, arXiv:2101.09853, 2.3.5.
Catalogue: ht-def-left-mapping-space-hom-l-x-x-y. -/
@[simp]
lemma addBottom_map_apply_succ {m n : SimplexCategory} (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (addBottom.map f).toOrderHom i.succ = (f.toOrderHom i).succ :=
  rfl

end SimplexCategory

namespace SSet

open SimplexCategory in
/-- The right mapping space `Hom^R_X(x, y)`: its `n`-simplices are the `(n+1)`-simplices of `X`
whose last vertex is `y` and whose last face `d_{n+1}` is the totally degenerate simplex at `x`;
a subcomplex of the décalage `addTop.op ⋙ X`. Defined for every simplicial set `X`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2, before Proposition 1.2.2.3
(introducing Hom^R); Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853, 2.3.5;
Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.2.3.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Exercise D.6.i.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2.
Catalogue: ht-def-right-mapping-space-hom-r-x-x-y. -/
def homR (X : SSet.{u}) (x y : X _⦋0⦌) : Subcomplex (addTop.op ⋙ X) where
  obj n := {σ | X.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ (Fin.last _)).op σ = y ∧
    X.map (δ (Fin.last (n.unop.len + 1))).op σ = X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x}
  map {n m} f σ hσ := by
    have e₁ : SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ (Fin.last _) ≫ addTop.map f.unop =
        SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ (Fin.last _) := by
        ext i; exact congrArg Fin.val (addTop_map_apply_last f.unop)
    have e₂ : δ (Fin.last (m.unop.len + 1)) ≫ addTop.map f.unop =
        f.unop ≫ δ (Fin.last (n.unop.len + 1)) := by
        ext i
        exact congrArg Fin.val ((congrArg _ (Fin.succAbove_last_apply i)).trans
          ((addTop_map_apply_castSucc f.unop i).trans (Fin.succAbove_last_apply _).symm))
    have e₃ : f.unop ≫ SimplexCategory.const n.unop ⦋0⦌ 0 =
        SimplexCategory.const m.unop ⦋0⦌ 0 := rfl
    obtain ⟨h₁, h₂⟩ := hσ
    show _ ∧ _
    simp only [Functor.comp_map, Functor.op_map]
    refine ⟨?_, ?_⟩
    · rw [← h₁, ← e₁]; exact (Functor.map_comp_apply X _ _ σ).symm
    · calc _ = X.map (δ (Fin.last (m.unop.len + 1)) ≫ addTop.map f.unop).op σ :=
            (Functor.map_comp_apply X _ _ σ).symm
        _ = X.map f.unop.op (X.map (δ (Fin.last (n.unop.len + 1))).op σ) := by
            rw [e₂]; exact Functor.map_comp_apply X _ _ σ
        _ = _ := by rw [h₂, ← e₃]; exact (Functor.map_comp_apply X _ _ x).symm

open SimplexCategory in
/-- The left mapping space `Hom^L_X(x, y)`: its `n`-simplices are the `(n+1)`-simplices of `X` with
`x` as vertex `0` and with the totally degenerate simplex at `y` as face `d_0`; a subcomplex of the
décalage `addBottom.op ⋙ X`. Defined for every simplicial set `X`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Remark 1.2.2.5 (dual to Hom^R).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Exercise D.6.i.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, §1.2.2.
Catalogue: ht-def-left-mapping-space-hom-l-x-x-y. -/
def homL (X : SSet.{u}) (x y : X _⦋0⦌) : Subcomplex (addBottom.op ⋙ X) where
  obj n := {σ | X.map (SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ 0).op σ = x ∧
    X.map (δ (0 : Fin (n.unop.len + 2))).op σ = X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op y}
  map {n m} f σ hσ := by
    have e₁ : SimplexCategory.const ⦋0⦌ ⦋m.unop.len + 1⦌ 0 ≫ addBottom.map f.unop =
        SimplexCategory.const ⦋0⦌ ⦋n.unop.len + 1⦌ 0 := by
        ext i; exact congrArg Fin.val (addBottom_map_apply_zero f.unop)
    have e₂ : δ (0 : Fin (m.unop.len + 2)) ≫ addBottom.map f.unop =
        f.unop ≫ δ (0 : Fin (n.unop.len + 2)) := by
        ext i
        exact congrArg Fin.val ((congrArg _ (Fin.zero_succAbove i)).trans
          ((addBottom_map_apply_succ f.unop i).trans (Fin.zero_succAbove _).symm))
    have e₃ : f.unop ≫ SimplexCategory.const n.unop ⦋0⦌ 0 =
        SimplexCategory.const m.unop ⦋0⦌ 0 := rfl
    obtain ⟨h₁, h₂⟩ := hσ
    show _ ∧ _
    simp only [Functor.comp_map, Functor.op_map]
    refine ⟨?_, ?_⟩
    · rw [← h₁, ← e₁]; exact (Functor.map_comp_apply X _ _ σ).symm
    · calc _ = X.map (δ (0 : Fin (m.unop.len + 2)) ≫ addBottom.map f.unop).op σ :=
            (Functor.map_comp_apply X _ _ σ).symm
        _ = X.map f.unop.op (X.map (δ (0 : Fin (n.unop.len + 2))).op σ) := by
            rw [e₂]; exact Functor.map_comp_apply X _ _ σ
        _ = _ := by rw [h₂, ← e₃]; exact (Functor.map_comp_apply X _ _ y).symm

/-- The category `sSet_{*,*} = ∂Δ¹/sSet` of simplicial sets with two chosen vertices, as the
under category of `Δ⁰ ⨿ Δ⁰ ≅ ∂Δ¹`; the Joyal model structure is not recorded here.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §1.8 and §4.
Catalogue: ht-def-mapping-space-hom-a-x-in-sset. -/
abbrev TwicePointed : Type (u + 1) := Under (Δ[0] ⨿ Δ[0] : SSet.{u})

/-- The simplicial set underlying `pinch P`: `P` with the fibre over each vertex `e` of `Δ¹`
collapsed to a new point `inr e` (present even if the fibre is empty).
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §9, before Lemma 9.3.
Catalogue: ht-not-collapsed-simplex-delta-n-i-i-1. -/
def pinchObj (P : Over (Δ[1] : SSet.{u})) : SSet.{u} where
  obj n := Quot fun s t : P.left.obj n ⊕ Fin 2 ↦ ∃ a e, s = .inl a ∧ t = .inr e ∧
    stdSimplex.objEquiv (P.hom.app n a) = SimplexCategory.const n.unop ⦋1⦌ e
  map f := ↾Quot.map (Sum.map (P.left.map f) id) (by
    rintro _ _ ⟨a, e, rfl, rfl, h⟩
    refine ⟨_, e, rfl, rfl, ?_⟩
    rw [NatTrans.naturality_apply, stdSimplex.map_apply, Equiv.apply_symm_apply, h]
    rfl)
  map_id n := by
    ext s; obtain ⟨a | e⟩ := s <;>
      simp only [Quot.map, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
        CategoryTheory.Functor.map_id, Sum.map_inl, Sum.map_inr, id_eq, id_apply]
  map_comp f g := by
    ext s; obtain ⟨a | e⟩ := s <;>
      simp only [Quot.map, TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk,
        Functor.map_comp, Sum.map_inl, Sum.map_inr, id_eq, comp_apply]

/-- Collapsing the fibres over `0` and `1` of a simplicial set over `Δ¹` to the two basepoints:
a functor `sSet/Δ¹ ⥤ sSet_{*,*}`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §9, before Lemma 9.3.
Catalogue: ht-not-collapsed-simplex-delta-n-i-i-1. -/
noncomputable def pinch : Over (Δ[1] : SSet.{u}) ⥤ TwicePointed.{u} where
  obj P := Under.mk (coprod.desc (const (Quot.mk _ (.inr 0))) (const (Quot.mk _ (.inr 1))) :
    _ ⟶ pinchObj P)
  map {P Q} g := Under.homMk
    { app n := ↾Quot.map (Sum.map (g.left.app n) id) (by
        rintro _ _ ⟨a, e, rfl, rfl, h⟩
        exact ⟨_, e, rfl, rfl, by rw [← h, ← Over.w g]; rfl⟩)
      naturality _ _ f := by
        ext s; obtain ⟨a | e⟩ := s <;>
          simp only [pinchObj, Quot.map, Fin.isValue, Under.mk_right, TypeCat.Fun.toFun_apply,
            comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Sum.map_inl, Sum.map_inr, id_eq,
            NatTrans.naturality_apply] }
    (by
      apply coprod.hom_ext <;>
        simp only [Fin.isValue, Under.mk_right, Under.mk_hom, coprod.desc_comp] <;> rfl)
  map_id P := by ext n s; obtain ⟨a | e⟩ := s <;> rfl
  map_comp f g := by ext n s; obtain ⟨a | e⟩ := s <;> rfl

/-- The collapsed simplex `Δⁿ_{i|i+1}` for `0 ≤ i < n`: `Δⁿ` with the face `[0, …, i]` collapsed
to the first basepoint and the face `[i+1, …, n]` to the second (the fibres of the surjection
`Δⁿ ⟶ Δ¹` determined by `i`). For `n = 0` there is no such `i`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §9, before Lemma 9.3.
Catalogue: ht-not-collapsed-simplex-delta-n-i-i-1. -/
noncomputable def collapsedSimplex (n : ℕ) (i : Fin n) : TwicePointed.{u} :=
  pinch.obj (Over.mk (stdSimplex.map (SimplexCategory.mkHom
    ⟨fun j ↦ if (j : ℕ) ≤ i then 0 else 1, fun a b h ↦ by
      have h' : (a : ℕ) ≤ b := h
      dsimp only
      split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩) :
      (Δ[n] : SSet.{u}) ⟶ Δ[1]))

/-- The mapping space `hom(A, X)` of basepoint-preserving maps in `sSet_{*,*}`: the pullback of
`X^A ⟶ X^{∂Δ¹}` (restriction to the basepoints of `A`) along the vertex `* ⟶ X^{∂Δ¹}` naming
the basepoints of `X`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §1.8 and §4.
Catalogue: ht-def-mapping-space-hom-a-x-in-sset. -/
noncomputable def mappingSpace (A X : TwicePointed.{u}) : SSet.{u} :=
  pullback (eHomWhiskerRight SSet A.hom X.right) (eHomEquiv SSet X.hom)

/-- The cosimplicial object `C^R`, `n ↦ Δ^{n+1}_{n|n+1}`: `Δ^{n+1} = Δⁿ ⋆ Δ⁰` pinched over the
map to `Δ¹ = Δ⁰ ⋆ Δ⁰`; a map `f` acts by `f ⋆ Δ⁰`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §4.3.
Catalogue: ht-con-the-cosimplicial-objects-c-l-ccyl-c-r. -/
noncomputable def CR : CosimplicialObject TwicePointed.{u} :=
  ((𝟭 SimplexCategory).toOver ⦋0⦌ (fun n ↦ SimplexCategory.const n ⦋0⦌ 0) (fun _ ↦ rfl) ⋙
    Over.post SimplexCategory.addTop ⋙ Over.post stdSimplex.{u}) ⋙ pinch

/-- The cosimplicial object `C^L`, `n ↦ Δ^{n+1}_{0|1}`: `Δ^{n+1} = Δ⁰ ⋆ Δⁿ` pinched over the map
to `Δ¹`; a map `f` acts by `Δ⁰ ⋆ f`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §4.3.
Catalogue: ht-con-the-cosimplicial-objects-c-l-ccyl-c-r. -/
noncomputable def CL : CosimplicialObject TwicePointed.{u} :=
  ((𝟭 SimplexCategory).toOver ⦋0⦌ (fun n ↦ SimplexCategory.const n ⦋0⦌ 0) (fun _ ↦ rfl) ⋙
    Over.post SimplexCategory.addBottom ⋙ Over.post stdSimplex.{u}) ⋙ pinch

/-- The cosimplicial object `Ccyl`, `n ↦ Δⁿ × Δ¹` with `Δⁿ × {0}` and `Δⁿ × {1}` each collapsed.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §4.3.
Catalogue: ht-con-the-cosimplicial-objects-c-l-ccyl-c-r. -/
noncomputable def Ccyl : CosimplicialObject TwicePointed.{u} :=
  (stdSimplex.{u} ⋙ tensorRight Δ[1]).toOver Δ[1] (fun _ ↦ snd _ _)
    (fun _ ↦ whiskerRight_snd _ _) ⋙ pinch

/-- The retraction `r_R : Δⁿ × Δ¹ ⟶ Δ^{n+1}`, `(i, 0) ↦ i`, `(i, 1) ↦ n + 1`, on `k`-simplices
`(a, b) ↦ (j ↦ if b j = 0 then a j else n + 1)`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §4.3; Shulman, All
(∞,1)-toposes have strict univalent universes, arXiv:1904.07004.
Catalogue: ht-con-the-cosimplicial-objects-c-l-ccyl-c-r.
Catalogue: ht-not-last-shuffle-map. -/
def retractionR (n : SimplexCategory) :
    stdSimplex.{u}.obj n ⊗ Δ[1] ⟶ stdSimplex.obj (SimplexCategory.addTop.obj n) where
  app k := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun j := if (stdSimplex.objEquiv x.2).toOrderHom j = 0 then
          ((stdSimplex.objEquiv x.1).toOrderHom j).castSucc else Fin.last _
      monotone' j j' h := by
        have hb := (stdSimplex.objEquiv x.2).toOrderHom.monotone h
        have ha := (stdSimplex.objEquiv x.1).toOrderHom.monotone h
        dsimp only
        by_cases h₁ : (stdSimplex.objEquiv x.2).toOrderHom j = 0 <;>
          by_cases h₂ : (stdSimplex.objEquiv x.2).toOrderHom j' = 0 <;>
          simp only [h₁, h₂, ↓reduceIte]
        all_goals first
          | exact le_rfl
          | exact Fin.le_last _
          | exact Fin.castSucc_le_castSucc_iff.2 ha
          | exact absurd (Fin.le_zero_iff.1 (hb.trans_eq h₂)) h₁ })
  naturality _ _ _ := rfl

/-- The retraction `r_L : Δⁿ × Δ¹ ⟶ Δ^{n+1}`, `(i, 0) ↦ 0`, `(i, 1) ↦ i + 1`, on `k`-simplices
`(a, b) ↦ (j ↦ if b j = 0 then 0 else a j + 1)`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §4.3; Shulman, All
(∞,1)-toposes have strict univalent universes, arXiv:1904.07004.
Catalogue: ht-con-the-cosimplicial-objects-c-l-ccyl-c-r. -/
def retractionL (n : SimplexCategory) :
    stdSimplex.{u}.obj n ⊗ Δ[1] ⟶ stdSimplex.obj (SimplexCategory.addBottom.obj n) where
  app k := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun j := if (stdSimplex.objEquiv x.2).toOrderHom j = 0 then 0 else
          ((stdSimplex.objEquiv x.1).toOrderHom j).succ
      monotone' j j' h := by
        have hb := (stdSimplex.objEquiv x.2).toOrderHom.monotone h
        have ha := (stdSimplex.objEquiv x.1).toOrderHom.monotone h
        dsimp only
        by_cases h₁ : (stdSimplex.objEquiv x.2).toOrderHom j = 0 <;>
          by_cases h₂ : (stdSimplex.objEquiv x.2).toOrderHom j' = 0 <;>
          simp only [h₁, h₂, ↓reduceIte]
        all_goals first
          | exact le_rfl
          | exact Fin.zero_le _
          | exact Fin.succ_le_succ_iff.2 ha
          | exact absurd (Fin.le_zero_iff.1 (hb.trans_eq h₂)) h₁ })
  naturality _ _ _ := rfl

/-- The comparison map `Ccyl ⟶ C^R` of cosimplicial objects in `sSet_{*,*}`: in degree `n` the
quotient of the retraction `r_R : Δⁿ × Δ¹ ⟶ Δ^{n+1}`, which lies over `Δ¹` and is natural in `n`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §4.3.
Catalogue: ht-con-the-cosimplicial-objects-c-l-ccyl-c-r. -/
noncomputable def ccylToCR : Ccyl.{u} ⟶ CR.{u} where
  app n := pinch.map (Over.homMk (retractionR n) (by
    ext k ⟨a, b⟩
    apply stdSimplex.objEquiv.injective
    ext j : 3
    change (SimplexCategory.addTop.map (SimplexCategory.const n ⦋0⦌ 0)).toOrderHom
      (if (stdSimplex.objEquiv b).toOrderHom j = 0 then
        ((stdSimplex.objEquiv a).toOrderHom j).castSucc else Fin.last _) =
      (stdSimplex.objEquiv b).toOrderHom j
    by_cases h : (stdSimplex.objEquiv b).toOrderHom j = 0
    · simp only [h, ↓reduceIte, SimplexCategory.addTop_map_apply_castSucc]; rfl
    · simp only [h, ↓reduceIte]
      refine (SimplexCategory.addTop_map_apply_last _).trans ?_
      generalize (stdSimplex.objEquiv b).toOrderHom j = e at h ⊢
      fin_cases e
      · exact absurd rfl h
      · rfl))
  naturality m n f := by
    refine (pinch.map_comp _ _).symm.trans (Eq.trans ?_ (pinch.map_comp _ _))
    congr 1
    ext k ⟨a, b⟩ : 5
    apply stdSimplex.objEquiv.injective
    ext j : 3
    change (if (stdSimplex.objEquiv b).toOrderHom j = 0 then
        (f.toOrderHom ((stdSimplex.objEquiv a).toOrderHom j)).castSucc else Fin.last _) =
      (SimplexCategory.addTop.map f).toOrderHom
        (if (stdSimplex.objEquiv b).toOrderHom j = 0 then
          ((stdSimplex.objEquiv a).toOrderHom j).castSucc else Fin.last _)
    by_cases h : (stdSimplex.objEquiv b).toOrderHom j = 0
    · simp only [h, ↓reduceIte, SimplexCategory.addTop_map_apply_castSucc]
    · simp only [h, ↓reduceIte]
      exact (SimplexCategory.addTop_map_apply_last _).symm

/-- The comparison map `Ccyl ⟶ C^L` of cosimplicial objects in `sSet_{*,*}`: in degree `n` the
quotient of the retraction `r_L : Δⁿ × Δ¹ ⟶ Δ^{n+1}`, which lies over `Δ¹` and is natural in `n`.
Original citation: Riehl, Categorical Homotopy Theory, §15.4.
See more: Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, §4.3.
Catalogue: ht-con-the-cosimplicial-objects-c-l-ccyl-c-r. -/
noncomputable def ccylToCL : Ccyl.{u} ⟶ CL.{u} where
  app n := pinch.map (Over.homMk (retractionL n) (by
    ext k ⟨a, b⟩
    apply stdSimplex.objEquiv.injective
    ext j : 3
    change (SimplexCategory.addBottom.map (SimplexCategory.const n ⦋0⦌ 0)).toOrderHom
      (if (stdSimplex.objEquiv b).toOrderHom j = 0 then 0 else
        ((stdSimplex.objEquiv a).toOrderHom j).succ) =
      (stdSimplex.objEquiv b).toOrderHom j
    by_cases h : (stdSimplex.objEquiv b).toOrderHom j = 0
    · simp only [h, ↓reduceIte]
      exact SimplexCategory.addBottom_map_apply_zero _
    · simp only [h, ↓reduceIte, SimplexCategory.addBottom_map_apply_succ]
      generalize (stdSimplex.objEquiv b).toOrderHom j = e at h ⊢
      fin_cases e
      · exact absurd rfl h
      · rfl))
  naturality m n f := by
    refine (pinch.map_comp _ _).symm.trans (Eq.trans ?_ (pinch.map_comp _ _))
    congr 1
    ext k ⟨a, b⟩ : 5
    apply stdSimplex.objEquiv.injective
    ext j : 3
    change (if (stdSimplex.objEquiv b).toOrderHom j = 0 then 0 else
        (f.toOrderHom ((stdSimplex.objEquiv a).toOrderHom j)).succ) =
      (SimplexCategory.addBottom.map f).toOrderHom
        (if (stdSimplex.objEquiv b).toOrderHom j = 0 then 0 else
          ((stdSimplex.objEquiv a).toOrderHom j).succ)
    by_cases h : (stdSimplex.objEquiv b).toOrderHom j = 0
    · simp only [h, ↓reduceIte]
      exact (SimplexCategory.addBottom_map_apply_zero _).symm
    · simp only [h, ↓reduceIte, SimplexCategory.addBottom_map_apply_succ]

end SSet
