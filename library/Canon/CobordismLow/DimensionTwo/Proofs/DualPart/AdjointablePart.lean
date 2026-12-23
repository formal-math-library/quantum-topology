import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.AdjointCells
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges
import Canon.Lemmas.CobordismLow.DimensionOne.DualizableSub

/-!
# The part of a symmetric monoidal complete 2-fold Segal space on adjointable morphisms

The points all of whose 1-morphisms are adjointable form a symmetric monoidal complete 2-fold
Segal space, in which every 1-morphism has both adjoints: adjointable morphisms contain the
invertible ones and are closed under composites and tensor products.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_adjointablePart`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLow.DualLink

namespace CobordismLow.DimensionTwo.DualPart

/-- An edge of a level, as a morphism of indices. -/
def edgeHom {K : Fin 2 → SimplexCategory} (θ : ⦋1⦌ ⟶ K 0) (w : ⦋0⦌ ⟶ K 1) : cellIndex 1 0 ⟶ K :=
  fun j => match j with
    | ⟨0, _⟩ => θ
    | ⟨1, _⟩ => w

/-- Morphisms of indices of length two agree when both entries do. -/
theorem hom_two_ext {K L : Fin 2 → SimplexCategory} {f g : K ⟶ L} (h₀ : f 0 = g 0)
    (h₁ : f 1 = g 1) : f = g :=
  funext fun j => match j with
    | ⟨0, _⟩ => h₀
    | ⟨1, _⟩ => h₁

/-- Every vertex of a triangle is on a face. -/
theorem exists_succAbove : ∀ w : Fin 3, ∃ (j : Fin 3) (c : Fin 2), j.succAbove c = w := by
  decide

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- A constant edge has an adjointable image. -/
theorem isAdjointable_edgeImage_const {m : SegalGamma} (g : m ⟶ (1 : ℕ))
    {K : Fin 2 → SimplexCategory} (v : cellIndex 1 0 ⟶ K) (i : Fin ((K 0).len + 1))
    (h : v 0 = SimplexCategory.const ⦋1⦌ (K 0) i) (z : ((C.obj m).obj (op K)) _⦋0⦌) :
    IsAdjointable ((C.obj (1 : ℕ)).cells 1) (edgeImage g v z) := by
  let σ : cellIndex 1 0 ⟶ cellIndex 0 0 := (cellIndexFunctor 1 2).map
    ((SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, 𝟙 ⦋0⦌) :
      ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋0⦌, ⦋0⦌))
  let v' : cellIndex 0 0 ⟶ K := fun j => match j with
    | ⟨0, _⟩ => SimplexCategory.const ⦋0⦌ (K 0) i
    | ⟨1, _⟩ => v 1
  have e : v = σ ≫ v' := hom_two_ext
    (h.trans (SimplexCategory.const_comp ⦋1⦌ (SimplexCategory.const ⦋0⦌ (K 0) i) 0).symm)
    (Category.id_comp (v 1)).symm
  rw [e, ← edgeImage_map]
  refine (isAdjointable_degenerate (Y := (C.obj (1 : ℕ)).cells 1)
    (((C.map g).app (op (cellIndex 0 0))).app (op ⦋0⦌)
      (((C.obj m).map v'.op).app (op ⦋0⦌) z))).congr (congrArg SSet.π₀.mk ?_)
  exact (congrArg (fun t => t.app (op ⦋0⦌) (((C.obj m).map v'.op).app (op ⦋0⦌) z))
    ((C.map g).naturality σ.op)).symm

include hC in
/-- The long side of a triangle with adjointable short sides has an adjointable image. -/
theorem isAdjointable_edgeImage_triangle {m : SegalGamma} (g : m ⟶ (1 : ℕ))
    {K : Fin 2 → SimplexCategory} {a b c : Fin ((K 0).len + 1)} (hab : a ≤ b) (hbc : b ≤ c)
    (w : ⦋0⦌ ⟶ K 1) (z : ((C.obj m).obj (op K)) _⦋0⦌)
    (h₁ : IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (edgeImage g (edgeHom (SimplexCategory.mkOfLe a b hab) w) z))
    (h₂ : IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (edgeImage g (edgeHom (SimplexCategory.mkOfLe b c hbc) w) z)) :
    IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (edgeImage g (edgeHom (SimplexCategory.mkOfLe a c (hab.trans hbc)) w) z) := by
  let T : cellIndex 2 0 ⟶ K := fun j => match j with
    | ⟨0, _⟩ => SimplexCategory.mkOfLeComp a b c hab hbc
    | ⟨1, _⟩ => w
  let s : levelPoint ((C.obj (1 : ℕ)).cells 1) 2 :=
    ((C.map g).app (op (cellIndex 2 0))).app (op ⦋0⦌) (((C.obj m).map T.op).app (op ⦋0⦌) z)
  have side : ∀ (i j : Fin 3) (φ : ⦋1⦌ ⟶ K 0),
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left ≫ SimplexCategory.mkOfLeComp a b c hab hbc = φ →
      edgeOf ((C.obj (1 : ℕ)).cells 1) s i j = edgeImage g (edgeHom φ w) z := by
    intro i j φ e
    let α : cellIndex 1 0 ⟶ cellIndex 2 0 := (cellIndexFunctor 1 2).map
      ((SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left, 𝟙 ⦋0⦌) :
        ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋2⦌, ⦋0⦌))
    rw [show edgeHom φ w = α ≫ T from hom_two_ext e.symm (Category.id_comp w).symm,
      ← edgeImage_map]
    exact (congrArg (fun t => t.app (op ⦋0⦌) (((C.obj m).map T.op).app (op ⦋0⦌) z))
      ((C.map g).naturality α.op)).symm
  have ext : ∀ (x y : Fin 3) (h : x ≤ y) (p q : Fin ((K 0).len + 1)) (hpq : p ≤ q),
      ![a, b, c] x = p → ![a, b, c] y = q →
      SimplexCategory.mkOfLe x (x ⊔ y) le_sup_left ≫ SimplexCategory.mkOfLeComp a b c hab hbc =
        SimplexCategory.mkOfLe p q hpq := by
    intro x y h p q hpq hx hy
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => ?_))
    have hval : ∀ i : Fin 3,
        (SimplexCategory.mkOfLeComp a b c hab hbc).toOrderHom i = ![a, b, c] i := fun i => by
      fin_cases i <;> rfl
    match r with
    | 0 => exact (hval x).trans hx
    | 1 => exact (hval _).trans ((congrArg ![a, b, c] (sup_of_le_right h)).trans hy)
  have := isAdjointable_composite (isSegalSpace_cells_row hC _) (isSegalSpace_cells_column hC _)
    (isCompleteSegalSpace_cells_row hC _ _) (isCompleteSegalSpace_cells_row hC _ _)
    (side 0 1 _ (ext 0 1 (by decide) a b hab rfl rfl) ▸ h₁)
    (side 1 2 _ (ext 1 2 (by decide) b c hbc rfl rfl) ▸ h₂)
  rwa [side 0 2 _ (ext 0 2 (by decide) a c (hab.trans hbc) rfl rfl)] at this

/-- The 1-morphisms along the identity of `⟨1⟩` are the restrictions. -/
theorem edgeImage_id {K : Fin 2 → SimplexCategory} (v : cellIndex 1 0 ⟶ K)
    (z : ((C.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    edgeImage (@CategoryStruct.id SegalGamma _ (1 : ℕ)) v z =
      ((C.obj (1 : ℕ)).map v.op).app (op ⦋0⦌) z := by
  unfold edgeImage
  rw [C.map_id]
  rfl

/-- A point is in the part when every edge of its level lies in a restriction in the part. -/
theorem hasAdjointableEdges_of_cover {m : SegalGamma} {K : Fin 2 → SimplexCategory}
    (z : ((C.obj m).obj (op K)) _⦋0⦌)
    (h : ∀ v : cellIndex 1 0 ⟶ K, ∃ (L : Fin 2 → SimplexCategory) (f : L ⟶ K),
      HasAdjointableEdges C m (op L) (((C.obj m).map f.op).app (op ⦋0⦌) z) ∧
        ∃ v', v' ≫ f = v) : HasAdjointableEdges C m (op K) z := by
  intro g v
  obtain ⟨L, f, hf, v', rfl⟩ := h v
  rw [← edgeImage_map]
  exact hf g v'

/-- An edge whose values in a direction are values of an operator there factors through it. -/
theorem exists_factor {L K : Fin 2 → SimplexCategory} (f : L ⟶ K) (v : cellIndex 1 0 ⟶ K)
    (θ : ⦋1⦌ ⟶ L 0) (w : ⦋0⦌ ⟶ L 1) (h₀ : θ ≫ f 0 = v 0) (h₁ : w ≫ f 1 = v 1) :
    ∃ v', v' ≫ f = v :=
  ⟨edgeHom θ w, hom_two_ext h₀ h₁⟩

include hC in
/-- A point with adjointable edges up to `p` and from `p` on has all edges adjointable. -/
theorem hasAdjointableEdges_of_halves {m : SegalGamma} {k : Fin 2 → SimplexCategory} {p q : ℕ}
    (z : ((C.obj m).obj (op ((sliceFunctor (0 : Fin 2) k).obj ⦋p + q⦌))) _⦋0⦌)
    (hp : HasAdjointableEdges C m _ (((C.obj m).map ((sliceFunctor (0 : Fin 2) k).map
      (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).op).app (op ⦋0⦌) z))
    (hq : HasAdjointableEdges C m _ (((C.obj m).map ((sliceFunctor (0 : Fin 2) k).map
      (SimplexCategory.subinterval (n := p + q) p q le_rfl)).op).app (op ⦋0⦌) z)) :
    HasAdjointableEdges C m _ z := by
  intro g v
  let K := (sliceFunctor (0 : Fin 2) k).obj ⦋p + q⦌
  have low : ∀ (a b : Fin (p + q + 1)) (hab : a ≤ b), b.val ≤ p →
      IsAdjointable ((C.obj (1 : ℕ)).cells 1)
        (edgeImage g (edgeHom (K := K) (SimplexCategory.mkOfLe a b hab) (v 1)) z) := by
    intro a b hab hb
    obtain ⟨v', hv'⟩ := exists_factor ((sliceFunctor (0 : Fin 2) k).map
      (SimplexCategory.subinterval (n := p + q) 0 p (by omega)))
      (edgeHom (K := K) (SimplexCategory.mkOfLe a b hab) (v 1))
      (SimplexCategory.mkOfLe (n := p) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab) (v 1)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
        | 0 => Fin.ext (Nat.add_zero _)
        | 1 => Fin.ext (Nat.add_zero _))))
      (Category.comp_id (v 1))
    rw [← hv', ← edgeImage_map]
    exact hp g v'
  have high : ∀ (a b : Fin (p + q + 1)) (hab : a ≤ b), p ≤ a.val →
      IsAdjointable ((C.obj (1 : ℕ)).cells 1)
        (edgeImage g (edgeHom (K := K) (SimplexCategory.mkOfLe a b hab) (v 1)) z) := by
    intro a b hab ha
    have : a.val ≤ b.val := hab
    have := b.isLt
    obtain ⟨v', hv'⟩ := exists_factor ((sliceFunctor (0 : Fin 2) k).map
      (SimplexCategory.subinterval (n := p + q) p q le_rfl))
      (edgeHom (K := K) (SimplexCategory.mkOfLe a b hab) (v 1))
      (SimplexCategory.mkOfLe (n := q) ⟨a.val - p, by omega⟩ ⟨b.val - p, by omega⟩
        (Fin.mk_le_mk.2 (Nat.sub_le_sub_right hab p))) (v 1)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
        | 0 => Fin.ext (Nat.sub_add_cancel ha)
        | 1 => Fin.ext (Nat.sub_add_cancel (ha.trans hab)))))
      (Category.comp_id (v 1))
    rw [← hv', ← edgeImage_map]
    exact hq g v'
  let θ : ⦋1⦌ ⟶ ⦋p + q⦌ := v 0
  obtain ⟨i, j, hij, e⟩ : ∃ (i j : Fin (p + q + 1)) (h : i ≤ j),
      θ = SimplexCategory.mkOfLe i j h :=
    ⟨θ.toOrderHom 0, θ.toOrderHom 1, θ.toOrderHom.monotone (Fin.zero_le _),
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
        | 0 => rfl
        | 1 => rfl))⟩
  rw [show v = edgeHom (K := K) (SimplexCategory.mkOfLe i j hij) (v 1) from hom_two_ext e rfl]
  rcases le_or_gt j.val p with hj | hj
  · exact low i j hij hj
  rcases le_or_gt p i.val with hi | hi
  · exact high i j hij hi
  have hm : i ≤ (⟨p, by omega⟩ : Fin (p + q + 1)) ∧ (⟨p, by omega⟩ : Fin (p + q + 1)) ≤ j :=
    ⟨Fin.le_def.2 hi.le, Fin.le_def.2 hj.le⟩
  exact isAdjointable_edgeImage_triangle hC g hm.1 hm.2 (v 1) z
    (low i _ hm.1 le_rfl) (high _ j hm.2 le_rfl)

include hC in
/-- An invertible 1-morphism has adjointable edges. -/
theorem hasAdjointableEdges_of_isInvertible {m : SegalGamma} (k : Fin 2 → SimplexCategory)
    {e : (((C.obj m).slice 0 (zeroAfter 0 k)) _⦋1⦌) _⦋0⦌}
    (he : IsInvertible ((C.obj m).slice 0 (zeroAfter 0 k)) e) :
    HasAdjointableEdges C m (op ((sliceFunctor (0 : Fin 2) (zeroAfter 0 k)).obj ⦋1⦌)) e := by
  intro g v
  let S := sliceFunctor (0 : Fin 2) (zeroAfter 0 k)
  let e' := ((C.map g).app (op (S.obj ⦋1⦌))).app (op ⦋0⦌) e
  have he' : IsInvertible ((C.obj (1 : ℕ)).slice 0 (zeroAfter 0 k)) e' :=
    IsInvertible.map (Functor.whiskerLeft S.op (C.map g)) he
  obtain ⟨c, hc⟩ := ((hC.2 (1 : ℕ)).2.2 0 k).2.bijective_mapπ₀.2
    (SSet.π₀.mk (X := (invSpace ((C.obj (1 : ℕ)).slice 0 (zeroAfter 0 k)) : SSet.{u}))
      ⟨e', fun i => by
        rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ from Subsingleton.elim _ _, op_id,
          CategoryTheory.Functor.map_id]
        exact he'⟩)
  obtain ⟨x, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  have h : SSet.π₀.mk (((C.obj (1 : ℕ)).map (S.map (SimplexCategory.σ (0 : Fin 1))).op).app
      (op ⦋0⦌) x) = SSet.π₀.mk e' := π₀_mk_app_eq (invSpace _).ι hc
  refine IsAdjointable.congr ?_ (isAdjointable_edgeImage_const (𝟙 _)
    (v ≫ S.map (SimplexCategory.σ (0 : Fin 1))) 0 ?_ x)
  · refine (congrArg SSet.π₀.mk (edgeImage_map _ _ _ x).symm).trans
      ((π₀_edgeImage_congr _ _ h).trans (congrArg SSet.π₀.mk ?_))
    exact (edgeImage_gammaMap g _ v e).trans (by rw [Category.comp_id])
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _))

/-- A point has adjointable edges when every vertical vertex has. -/
theorem hasAdjointableEdges_of_vertices {m : SegalGamma} {k : Fin 2 → SimplexCategory} {l : ℕ}
    (z : ((C.obj m).obj (op ((sliceFunctor (1 : Fin 2) k).obj ⦋l⦌))) _⦋0⦌)
    (h : ∀ i : Fin (l + 1), HasAdjointableEdges C m _ (((C.obj m).map
      ((sliceFunctor (1 : Fin 2) k).map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i)).op).app (op ⦋0⦌) z)) :
    HasAdjointableEdges C m _ z := by
  refine hasAdjointableEdges_of_cover z fun v => ?_
  let w : ⦋0⦌ ⟶ ⦋l⦌ := v 1
  refine ⟨_, _, h (w.toOrderHom 0), exists_factor _ v (v 0) (𝟙 _) (Category.comp_id (v 0)) ?_⟩
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r => by
    obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    rfl))

include hC in
/-- An edge of a simplex with adjointable steps is adjointable. -/
theorem hasAdjointableEdges_four (ω : levelPoint ((C.obj (1 : ℕ)).cells 1) 4)
    (h : ∀ i : Fin 4,
      IsAdjointable ((C.obj (1 : ℕ)).cells 1) (edgeOf _ ω i.castSucc i.succ)) :
    HasAdjointableEdges C (1 : ℕ) (op (cellIndex 4 0)) ω := by
  intro g v
  refine isAdjointable_edgeImage_of_segalMorphism hC v ω (fun β => ?_) g
  rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert)]
  let K := cellIndex 4 0
  have step : ∀ (a : ℕ) (ha : a + 1 < 5), IsAdjointable ((C.obj (1 : ℕ)).cells 1) (edgeImage (𝟙 _)
      (edgeHom (K := K) (SimplexCategory.mkOfLe (n := 4) ⟨a, by omega⟩ ⟨a + 1, ha⟩
        (Fin.mk_le_mk.2 (Nat.le_add_right a 1))) (𝟙 _)) ω) := fun a ha => by
    let i : Fin 4 := ⟨a, by omega⟩
    have e : edgeHom (K := K) (SimplexCategory.mkOfLe (n := 4) ⟨a, by omega⟩ ⟨a + 1, ha⟩
        (Fin.mk_le_mk.2 (Nat.le_add_right a 1))) (𝟙 _) = (cellIndexFunctor 1 2).map
          ((SimplexCategory.mkOfLe i.castSucc (i.castSucc ⊔ i.succ) le_sup_left, 𝟙 ⦋0⦌) :
            ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋4⦌, ⦋0⦌)) := by
      refine hom_two_ext ?_ rfl
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => ?_))
      match r with
      | 0 => rfl
      | 1 => exact (sup_of_le_right i.castSucc_le_succ).symm
    rw [e]
    exact (congrArg (IsAdjointable _) (edgeImage_id _ ω)).mpr (h i)
  have key : ∀ (d a : ℕ) (ha : a + d < 5), IsAdjointable ((C.obj (1 : ℕ)).cells 1)
      (edgeImage (𝟙 _) (edgeHom (K := K) (SimplexCategory.mkOfLe (n := 4) ⟨a, by omega⟩
        ⟨a + d, ha⟩ (Fin.mk_le_mk.2 (Nat.le_add_right a d))) (𝟙 _)) ω) := by
    intro d
    induction d with
    | zero =>
      intro a ha
      refine isAdjointable_edgeImage_const (C := C) (m := (1 : ℕ)) (K := K) _ _
        (⟨a, Nat.lt_of_le_of_lt (Nat.le_add_right a 0) ha⟩ : Fin 5) ?_ _
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
        | 0 => rfl
        | 1 => rfl))
    | succ d ih =>
      intro a ha
      have h₁ := ih a (by omega)
      have h₂ := step (a + d) (by omega)
      exact isAdjointable_edgeImage_triangle (K := K) hC _
        (a := (⟨a, by omega⟩ : Fin 5)) (b := (⟨a + d, by omega⟩ : Fin 5))
        (c := (⟨a + (d + 1), ha⟩ : Fin 5)) (Fin.mk_le_mk.2 (Nat.le_add_right a d))
        (Fin.mk_le_mk.2 (Nat.le_succ _)) (𝟙 _) ω h₁ h₂
  let θ : ⦋1⦌ ⟶ ⦋4⦌ := v 0
  have hle : (θ.toOrderHom 0 : Fin 5).val ≤ (θ.toOrderHom 1 : Fin 5).val :=
    θ.toOrderHom.monotone (Fin.zero_le _)
  have hb : (θ.toOrderHom 0 : Fin 5).val + ((θ.toOrderHom 1 : Fin 5).val -
      (θ.toOrderHom 0 : Fin 5).val) < 5 := by
    rw [Nat.add_sub_cancel' hle]
    exact (θ.toOrderHom 1 : Fin 5).isLt
  rw [show v = edgeHom (K := K) (SimplexCategory.mkOfLe (n := 4)
      ⟨(θ.toOrderHom 0 : Fin 5).val, (θ.toOrderHom 0 : Fin 5).isLt⟩ ⟨_, hb⟩
      (Fin.mk_le_mk.2 (Nat.le_add_right _ _))) (𝟙 _) from
    hom_two_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
      | 0 => rfl
      | 1 => Fin.ext (Nat.add_sub_cancel' hle).symm)))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
      Subsingleton.elim (α := Fin 1) _ _)))]
  exact key _ _ hb

section Part

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {ι : D ⟶ C}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasAdjointableEdges C m K z)
include hC hι

/-- The part on adjointable morphisms has Kan complexes as spaces. -/
theorem kanComplex_adjointablePart (m : SegalGamma) (K : (Fin 2 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((D.obj m).obj K) :=
  have := kanComplex_obj hC m K
  (hι m K).1.kanComplex

/-- The part on adjointable morphisms is Segal in both directions. -/
theorem isSegalSpace_slice_adjointablePart (m : SegalGamma) (i : Fin 2)
    (k : Fin 2 → SimplexCategory) : IsSegalSpace ((D.obj m).slice i k) := by
  have hmem := fun m K => (hι m K).2
  have kC := kanComplex_obj hC
  have kD := kanComplex_adjointablePart hC hι
  have nat : ∀ m {K K' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : K ⟶ K'),
      (D.obj m).map f ≫ (ι.app m).app K' = (ι.app m).app K ≫ (C.obj m).map f :=
    fun m _ _ f => (ι.app m).naturality f
  have one : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  refine ⟨fun l => (hι m _).1.kanComplex, fun p q => ?_⟩
  have hK : ∀ l, SSet.KanComplex (((C.obj m).slice i k) _⦋l⦌) := fun l => kC m _
  have := hK (p + q)
  have := hK p
  have := hK q
  have := hK 0
  refine IsComponentInclusion.isHomotopyPullback (hι m _).1 (hι m _).1 (hι m _).1 (hι m _).1
    (nat m _) (nat m _) (nat m _) (nat m _) (fun z hp hq => (hmem m _ z).2 ?_)
    (((hC.2 m).1.1 i k).2 p q)
  have hp' := (hmem m _ _).1 hp
  have hq' := (hmem m _ _).1 hq
  rcases one i with rfl | rfl
  · exact hasAdjointableEdges_of_halves hC z hp' hq'
  · refine hasAdjointableEdges_of_cover z fun v => ?_
    let w : ⦋0⦌ ⟶ ⦋p + q⦌ := v 1
    rcases le_or_gt (w.toOrderHom 0).val p with hw | hw
    · refine ⟨_, _, hp', exists_factor _ v (v 0) (SimplexCategory.const ⦋0⦌ ⦋p⦌
        ⟨(w.toOrderHom 0).val, Nat.lt_succ_of_le hw⟩) (Category.comp_id (v 0)) ?_⟩
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r => by
        obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
        exact Fin.ext (Nat.add_zero _)))
    · have := (w.toOrderHom 0).isLt
      refine ⟨_, _, hq', exists_factor _ v (v 0) (SimplexCategory.const ⦋0⦌ ⦋q⦌
        ⟨(w.toOrderHom 0).val - p, by
          have : (w.toOrderHom 0).val < p + q + 1 := this
          show _ < q + 1
          omega⟩) (Category.comp_id (v 0)) ?_⟩
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r => by
        obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
        exact Fin.ext (Nat.sub_add_cancel hw.le)))

/-- The part on adjointable morphisms is complete in both directions. -/
theorem satisfiesCSS_adjointablePart (m : SegalGamma) (i : Fin 2) : SatisfiesCSS (D.obj m) i := by
  have hmem := fun m K => (hι m K).2
  have one : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  intro k
  refine isCompleteSegalSpace_of_componentInclusion
    (φ := Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op (ι.app m))
    (fun _ => (hι m _).1) ((hC.2 m).2.2 i k) (isSegalSpace_slice_adjointablePart hC hι m i _)
    (fun z hz => (hmem m _ z).2 ?_)
    (fun e he hs ht => (hmem m _ e).2 ?_)
  · have face := fun j : Fin 3 => (hmem m _ _).1 (hz j)
    rcases one i with rfl | rfl
    · refine hasAdjointableEdges_of_cover z fun v => ?_
      let θ : ⦋1⦌ ⟶ ⦋2⦌ := v 0
      obtain ⟨j, θ', hθ⟩ : ∃ (j : Fin 3) (θ' : ⦋1⦌ ⟶ ⦋1⦌),
          θ' ≫ SimplexCategory.δ j = θ := by
        have : ∀ (a b : Fin 3) (hab : a ≤ b), ∃ (j : Fin 3) (c d : Fin 2) (hcd : c ≤ d),
            j.succAbove c = a ∧ j.succAbove d = b := by decide
        obtain ⟨j, c, d, hcd, hc, hd⟩ := this (θ.toOrderHom 0) (θ.toOrderHom 1)
          (θ.toOrderHom.monotone (Fin.zero_le _))
        exact ⟨j, SimplexCategory.mkOfLe c d hcd, SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun r : Fin 2 => match r with
            | 0 => hc
            | 1 => hd))⟩
      exact ⟨_, _, face j, exists_factor _ v θ' (v 1) hθ (Category.comp_id (v 1))⟩
    · refine hasAdjointableEdges_of_cover z fun v => ?_
      let w : ⦋0⦌ ⟶ ⦋2⦌ := v 1
      obtain ⟨j, w', hw⟩ : ∃ (j : Fin 3) (w' : ⦋0⦌ ⟶ ⦋1⦌),
          w' ≫ SimplexCategory.δ j = w := by
        obtain ⟨j, c, hc⟩ := exists_succAbove (w.toOrderHom 0)
        exact ⟨j, SimplexCategory.const ⦋0⦌ ⦋1⦌ c, SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun r => by
            obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
            exact hc))⟩
      exact ⟨_, _, face j, exists_factor _ v (v 0) w' (Category.comp_id (v 0)) hw⟩
  · rcases one i with rfl | rfl
    · exact hasAdjointableEdges_of_isInvertible hC k he
    · refine hasAdjointableEdges_of_vertices e fun r => ?_
      fin_cases r
      · exact (hmem m _ _).1 hs
      · exact (hmem m _ _).1 ht

/-- The part on adjointable morphisms is symmetric monoidal. -/
theorem isSymmetricMonoidal_adjointablePart : IsSymmetricMonoidal D := by
  have hmem := fun m K => (hι m K).2
  have kC := kanComplex_obj hC
  have kD := kanComplex_adjointablePart hC hι
  have segal := isSegalSpace_slice_adjointablePart hC hι
  have nat : ∀ m {K K' : (Fin 2 → SimplexCategory)ᵒᵖ} (f : K ⟶ K'),
      (D.obj m).map f ≫ (ι.app m).app K' = (ι.app m).app K ≫ (C.obj m).map f :=
    fun m _ _ f => (ι.app m).naturality f
  refine ⟨fun m => ⟨fun i k => segal m i k, fun i k l => ?_⟩, fun m K => ?_⟩
  · have := kC m (op ((freezeFunctor i k).obj (zeroIndex 2)))
    have := kC m (op ((freezeFunctor i k).obj l))
    refine (hι m _).1.isWeakEquivalence (hι m _).1 (f := (C.obj m).map
      ((freezeFunctor i k).map (toZero l)).op) (nat m _) (fun z hz => (hmem m _ z).2 ?_)
      ((hC.2 m).1.2 i k l)
    intro g v
    let s : zeroIndex 2 ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
    have e : (freezeFunctor i k).map s ≫ (freezeFunctor i k).map (toZero l) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, show s ≫ toZero l = 𝟙 _ from
        hom_zeroIndex_ext _ _, CategoryTheory.Functor.map_id]
    have h := (hmem m _ _).1 hz g (v ≫ (freezeFunctor i k).map s)
    rwa [← Category.comp_id v, ← e, ← Category.assoc, ← edgeImage_map]
  · have := kC (m : ℕ) K
    have : ∀ _ : Fin m, SSet.KanComplex ((C.obj (1 : ℕ)).obj K) := fun _ => kC _ K
    refine IsComponentInclusion.isWeakEquivalence_pi_lift (hι (m : ℕ) K).1
      (fun _ => (hι (1 : ℕ) K).1) (fun β => ?_)
      (fun z hz => (hmem _ K z).2 fun g v => ?_) (hC.1.2 m K)
    · exact congrArg (fun t => t.app K) (ι.naturality (SegalGamma.segalMorphism m β))
    · refine isAdjointable_edgeImage_of_segalMorphism hC v z (fun β => ?_) g
      have h := (hmem _ K _).1 (hz β) (𝟙 _) v
      rwa [edgeImage_gammaMap, Category.comp_id] at h

/-- Every edge of the part on adjointable morphisms has both adjoints there. -/
theorem admitsAdjointCells_adjointablePart :
    AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 1) := by
  have hmem := fun m K => (hι m K).2
  have kC := kanComplex_obj hC
  let Y := (C.obj (1 : ℕ)).cells 1
  let ψ : (D.obj (1 : ℕ)).cells 1 ⟶ Y := cellsMap 1 (ι.app (1 : ℕ))
  refine admitsAdjointCells_of_componentInclusion (ψ := ψ) (fun _ _ => (hι _ _).1)
    (fun _ _ => kC _ _) (fun a l z hz => ?_) fun f => ?_
  · refine (hmem _ _ z).2 (hasAdjointableEdges_of_cover z fun v => ?_)
    let w : ⦋0⦌ ⟶ ⦋l⦌ := v 1
    refine ⟨_, _, (hmem _ _ _).1 (hz (w.toOrderHom 0)),
      exists_factor _ v (v 0) (𝟙 _) (Category.comp_id (v 0)) ?_⟩
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun r => by
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      rfl))
  have hf : IsAdjointable Y (mapPoint ψ f) := by
    have h := (hmem (1 : ℕ) (op (cellIndex 1 0)) (mapPoint ψ f)).1 ⟨f, rfl⟩ (𝟙 _) (𝟙 _)
    have h' := (congrArg (IsAdjointable Y) (edgeImage_id _ (mapPoint ψ f))).mp h
    exact h'.congr (congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) (mapPoint ψ f)))
      ((C.obj (1 : ℕ)).map_id _))
  have mem : ∀ {z : levelPoint Y 4}, AdmitsAdjoints.IsAdjunctionCell Y z →
      IsAdjointable Y (edgeOf Y z 1 2) → IsAdjointable Y (edgeOf Y z 2 3) →
      z ∈ Set.range (mapPoint ψ) := by
    intro z hz h₁ h₂
    have hT := π₀_triangleOf_eq (isSegalSpace_cells_row hC _)
      (isCompleteSegalSpace_cells_row hC _ _) hz
    have e₀ := π₀_mk_app_eq ((Y.δ (2 : Fin 3)).app (op ⦋0⦌)) hT
    have e₃ := π₀_mk_app_eq ((Y.δ (0 : Fin 3)).app (op ⦋0⦌)) hT
    rw [δ_two_triangleOf, δ_two_triangleOf] at e₀
    rw [δ_zero_triangleOf z (by decide) (by decide), δ_zero_triangleOf z (by decide) (by decide)]
      at e₃
    exact (hmem (1 : ℕ) _ z).2 (hasAdjointableEdges_four hC z fun i => by
      fin_cases i
      · exact h₂.congr e₀.symm
      · exact h₁
      · exact h₂
      · exact h₁.congr e₃)
  obtain ⟨z, hz, he, hp⟩ := hf.exists_right
  obtain ⟨z', hz', he', hp'⟩ := hf.exists_left
  exact ⟨⟨z, hz, he, mem hz (hf.congr he.symm) hp⟩,
    ⟨z', hz', he', mem hz' hp' (hf.congr he'.symm)⟩⟩

end Part

include hC in
/-- **The part on adjointable morphisms.** The points with adjointable 1-morphisms form a
symmetric monoidal complete 2-fold Segal space in which every 1-morphism has both adjoints. -/
theorem exists_adjointablePart :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasAdjointableEdges C m K z) ∧
      IsSymmetricMonoidalComplete D ∧ AdmitsAdjointCells ((D.obj (1 : ℕ)).cells 1) := by
  obtain ⟨D, ι, hι⟩ := exists_hom_componentInclusion C
    (fun m K => {z | HasAdjointableEdges C m K z})
    (fun _ _ _ _ h hx g v => (hx g v).congr (π₀_edgeImage_congr g v h))
    (fun m {K K'} f z hz g v => by
      have := hz g (v ≫ f.unop)
      rwa [← edgeImage_map] at this)
    (fun h K z hz g v => by
      have := hz (h ≫ g) v
      rwa [← edgeImage_gammaMap] at this)
  exact ⟨D, ι, hι, ⟨isSymmetricMonoidal_adjointablePart hC hι, fun m =>
    ⟨(isSymmetricMonoidal_adjointablePart hC hι).1 m,
      fun K => kanComplex_adjointablePart hC hι m (op K),
      fun i => satisfiesCSS_adjointablePart hC hι m i⟩⟩, admitsAdjointCells_adjointablePart hC hι⟩

end CobordismLow.DimensionTwo.DualPart
