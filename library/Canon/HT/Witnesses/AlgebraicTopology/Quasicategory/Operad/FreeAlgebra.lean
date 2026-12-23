import Canon.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra

universe u

open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Limits
open Simplicial Opposite SimplicialCategory SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra

namespace NerveLift

section Arrows

variable {C : Type} [Category.{0} C]

theorem arrow_conj {a b a' b' : C} (p : a ⟶ b) (ea : a' = a) (eb : b = b') :
    Arrow.mk (eqToHom ea ≫ p ≫ eqToHom eb) = Arrow.mk p := by
  subst ea
  subst eb
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl]

theorem arrow_comp {a b c a' b' c' : C} (p : a ⟶ b) (q : b ⟶ c)
    (p' : a' ⟶ b') (q' : b' ⟶ c')
    (ep : Arrow.mk p = Arrow.mk p') (eq' : Arrow.mk q = Arrow.mk q') :
    Arrow.mk (p ≫ q) = Arrow.mk (p' ≫ q') := by
  obtain ⟨rfl, rfl, hp⟩ := (Arrow.mk_eq_mk_iff _ _).mp ep
  obtain ⟨_, rfl, hq⟩ := (Arrow.mk_eq_mk_iff _ _).mp eq'
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl] at hp hq
  rw [hq, hp]

theorem arrow_map {B : Type} [Category.{0} B] (F : C ⥤ B) {a b a' b' : C}
    {p : a ⟶ b} {p' : a' ⟶ b'} (e : Arrow.mk p = Arrow.mk p') :
    Arrow.mk (F.map p) = Arrow.mk (F.map p') :=
  congrArg (fun r : Arrow C => Arrow.mk (F.map r.hom)) e

theorem arrow_eq {a b : C} {p q : a ⟶ b} (e : Arrow.mk p = Arrow.mk q) : p = q :=
  (Arrow.mk_inj _ _).1 e

end Arrows

/-- A morphism `p : a ⟶ b` is strongly `F`-coCartesian when, for every `q` out of `a`, any way of
factoring `F.map q` through `F.map p` comes from exactly one way of factoring `q` through `p`. -/
def IsStrongCocart {C B : Type} [Category.{0} C] [Category.{0} B] (F : C ⥤ B)
    {a b : C} (p : a ⟶ b) : Prop :=
  ∀ {c : C} (q : a ⟶ c) (r : F.obj b ⟶ F.obj c),
    F.map p ≫ r = F.map q → ∃! s : b ⟶ c, p ≫ s = q ∧ F.map s = r

theorem IsStrongCocart.of_arrow {C B : Type} [Category.{0} C] [Category.{0} B]
    {F : C ⥤ B} {a b a' b' : C} {p : a ⟶ b} {p' : a' ⟶ b'}
    (hp : IsStrongCocart F p) (e : Arrow.mk p' = Arrow.mk p) :
    IsStrongCocart F p' := by
  obtain ⟨rfl, rfl, he⟩ := (Arrow.mk_eq_mk_iff _ _).mp e
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl] at he
  subst he
  exact hp

section Horn

variable {C : Type} [Category.{0} C] {n : ℕ}

/-- The simplex of the horn `Λ[n+2, 0]` given by a map `φ` into `⦋n + 2⦌` that misses a vertex
other than `0`. -/
def hs {m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n + 2⦌)
    (avoid : ∃ v, v ≠ 0 ∧ ∀ i, φ.toOrderHom i ≠ v) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌ :=
  ⟨stdSimplex.objMk φ.toOrderHom, by
    rw [mem_horn_iff_notMem_range]
    obtain ⟨v, v0, hv⟩ := avoid
    refine ⟨v, v0, ?_⟩
    rintro ⟨i, hi⟩
    exact hv i hi⟩

variable (κ : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve C)

/-- The arrow of `C` that `κ` gives to the pair `i ≤ j` of vertices of a horn simplex `x`. -/
def ar {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (i j : Fin (m + 1)) (ij : i ≤ j) : Arrow C :=
  Arrow.mk ((κ.app _ x).map (homOfLE ij))

theorem ar_map {m m' : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (φ : ⦋m'⦌ ⟶ ⦋m⦌) (i j : Fin (m' + 1)) (ij : i ≤ j) :
    ar κ ((Λ[n + 2, 0] : SSet.{0}).map φ.op x) i j ij =
      ar κ x (φ.toOrderHom i) (φ.toOrderHom j) (φ.toOrderHom.monotone ij) := by
  unfold ar
  rw [NatTrans.naturality_apply]
  rfl

theorem ar_eq_of {m m' : ℕ}
    (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (x' : (Λ[n + 2, 0] : SSet.{0}) _⦋m'⦌)
    (i j : Fin (m + 1)) (ij : i ≤ j) (i' j' : Fin (m' + 1)) (ij' : i' ≤ j')
    (ei : x.1 i = x'.1 i') (ej : x.1 j = x'.1 j') :
    ar κ x i j ij = ar κ x' i' j' ij' := by
  have sameEdge : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe i j ij).op x =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe i' j' ij').op x' := by
    refine Subtype.ext (DFunLike.ext _ _ fun v => ?_)
    fin_cases v
    · exact ei
    · exact ej
  have left := ar_map κ x (SimplexCategory.mkOfLe i j ij) 0 1 (Fin.zero_le _)
  have right := ar_map κ x' (SimplexCategory.mkOfLe i' j' ij') 0 1 (Fin.zero_le _)
  rw [sameEdge] at left
  exact left.symm.trans right

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := by
  intro e
  have hval := congrArg Fin.val e
  simp [Fin.ext_iff] at hval

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := by
  intro e
  have hval := congrArg Fin.val e
  rw [Fin.val_two] at hval
  simp at hval

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := by
  intro e
  have hval := congrArg Fin.val e
  rw [Fin.val_two] at hval
  simp at hval

/-- A nonzero vertex of `Λ[n+2, 0]` different from `v`. It is also different from each `w ≤ v`
other than `1`. -/
def jOf (v : Fin (n + 3)) : Fin (n + 3) :=
  if v = 1 then 2 else 1

theorem jOf_ne_zero (v : Fin (n + 3)) : jOf v ≠ 0 := by
  unfold jOf
  split_ifs
  exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (v : Fin (n + 3)) : jOf v ≠ v := by
  unfold jOf
  split_ifs with v1
  · exact fun e => one_ne_two' (v1.symm.trans e.symm)
  · exact Ne.symm v1

/-- The vertex `v`, as a `0`-simplex of the horn. -/
def vtx (v : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ v)
    ⟨jOf v, jOf_ne_zero v, fun _ => (jOf_ne v).symm⟩

/-- The object of `C` to which `κ` sends the vertex `v`. -/
def V (v : Fin (n + 3)) : C :=
  (κ.app _ (vtx v)).obj 0

theorem obj_eq {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (i : Fin (m + 1)) :
    (κ.app _ x).obj i = V κ (x.1 i) := by
  have e := ar_eq_of κ x (vtx (x.1 i)) i i le_rfl 0 0 le_rfl rfl rfl
  exact congrArg Arrow.left e

/-- The edge `v → w` of the horn. It exists as soon as some nonzero vertex is different from both
`v` and `w`. -/
def edg (v w : Fin (n + 3)) (vw : v ≤ w) (miss : ∃ q, q ≠ 0 ∧ q ≠ v ∧ q ≠ w) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe v w vw) (by
    obtain ⟨q, q0, qv, qw⟩ := miss
    refine ⟨q, q0, fun i => ?_⟩
    fin_cases i
    · exact qv.symm
    · exact qw.symm)

/-- The morphism `V v ⟶ V w` that `κ` gives to the edge `v → w`. -/
def A (v w : Fin (n + 3)) (vw : v ≤ w) (miss : ∃ q, q ≠ 0 ∧ q ≠ v ∧ q ≠ w) :
    V κ v ⟶ V κ w :=
  eqToHom (obj_eq κ (edg v w vw miss) 0).symm ≫
    (κ.app _ (edg v w vw miss)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq κ (edg v w vw miss) 1)

theorem ar_eq_A {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (i j : Fin (m + 1)) (ij : i ≤ j) (miss : ∃ q, q ≠ 0 ∧ q ≠ x.1 i ∧ q ≠ x.1 j) :
    ar κ x i j ij =
      Arrow.mk (A κ (x.1 i) (x.1 j) (stdSimplex.monotone_apply x.1 ij) miss) := by
  have toEdge := ar_eq_of κ x (edg (x.1 i) (x.1 j) (stdSimplex.monotone_apply x.1 ij) miss)
    i j ij 0 1 (Fin.zero_le 1) rfl rfl
  exact toEdge.trans (arrow_conj _ _ _).symm

theorem A_self (v : Fin (n + 3)) (miss : ∃ q, q ≠ 0 ∧ q ≠ v ∧ q ≠ v) :
    A κ v v le_rfl miss = 𝟙 _ := by
  have atV := ar_eq_A κ (vtx v) 0 0 le_rfl miss
  refine arrow_eq ?_
  exact atV.symm.trans (congrArg Arrow.mk ((κ.app _ (vtx v)).map_id 0))

theorem A_comp (v w z : Fin (n + 3)) (vw : v ≤ w) (wz : w ≤ z)
    (q : Fin (n + 3)) (q0 : q ≠ 0) (qv : q ≠ v) (qw : q ≠ w) (qz : q ≠ z) :
    A κ v w vw ⟨q, q0, qv, qw⟩ ≫ A κ w z wz ⟨q, q0, qw, qz⟩ =
      A κ v z (vw.trans wz) ⟨q, q0, qv, qz⟩ := by
  let T := hs (SimplexCategory.mkOfLeComp v w z vw wz) ⟨q, q0, fun i => by
    fin_cases i; exacts [qv.symm, qw.symm, qz.symm]⟩
  have e01 := ar_eq_A κ T 0 1 (by decide) ⟨q, q0, qv, qw⟩
  have e12 := ar_eq_A κ T 1 2 (by decide) ⟨q, q0, qw, qz⟩
  have e02 := ar_eq_A κ T 0 2 (by decide) ⟨q, q0, qv, qz⟩
  refine arrow_eq ?_
  exact (arrow_comp _ _ _ _ e01.symm e12.symm).trans
    (((congrArg Arrow.mk ((κ.app _ T).map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2)))).symm).trans e02)

theorem jOf_ne_of {v w : Fin (n + 3)} (v1 : v ≠ 1) (vw : v ≤ w) : jOf w ≠ v := by
  unfold jOf
  split_ifs with w1
  · subst w1
    intro e
    have small : v.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using vw
    have big := congrArg Fin.val e
    rw [Fin.val_two] at big
    omega
  · exact Ne.symm v1

theorem eq_zero_of_le_one {v : Fin (n + 3)} (v1 : v ≠ 1) (le1 : v ≤ 1) : v = 0 := by
  have small : v.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using le1
  have other : v.val ≠ 1 := fun e => v1 (Fin.ext (by simpa using e))
  apply Fin.ext
  rw [Fin.val_zero]
  omega

end Horn

section Lift

variable {C B : Type} [Category.{0} C] [Category.{0} B] (F : C ⥤ B)

/-- A strongly `F`-coCartesian morphism gives an edge of the nerve that is coCartesian for
`N(F)`. -/
theorem isCocartesianEdge_nerveMap {a b : C} (p : a ⟶ b) (hp : IsStrongCocart F p) :
    IsCocartesianEdge (nerveMap F)
      (ComposableArrows.mk₁ p : (nerve C) _⦋1⦌) := by
  intro n κ θ hκ square
  obtain ⟨H, rfl⟩ := yonedaEquiv.symm.surjective θ
  -- Read the commutative square on arrows, then on vertices, then on edges.
  have overAr : ∀ {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
      (i j : Fin (m + 1)) (ij : i ≤ j),
      Arrow.mk (F.map (ar κ x i j ij).hom) =
        Arrow.mk (H.map (homOfLE (stdSimplex.monotone_apply x.1 ij))) := fun x i j ij =>
    congrArg (fun ψ => Arrow.mk ((ψ.app _ x : ComposableArrows B _).map (homOfLE ij))) square.w
  have overV : ∀ v, F.obj (V κ v) = H.obj v := fun v =>
    congrArg Arrow.left (overAr (vtx v) 0 0 le_rfl)
  have overA : ∀ v w vw miss,
      Arrow.mk (F.map (A κ v w vw miss)) = Arrow.mk (H.map (homOfLE vw)) := by
    intro v w vw miss
    have viaEdge := arrow_map F (ar_eq_A κ (edg v w vw miss) 0 1 (Fin.zero_le 1) miss).symm
    exact viaEdge.trans (overAr (edg v w vw miss) 0 1 (Fin.zero_le 1))
  -- On the edge `0 → 1` the horn is `p`, which is strongly coCartesian.
  have free01 : ∃ q, q ≠ 0 ∧ q ≠ (0 : Fin (n + 3)) ∧ q ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', Ne.symm one_ne_two'⟩
  have cocart : IsStrongCocart F (A κ 0 1 (Fin.zero_le 1) free01) := by
    refine hp.of_arrow ((ar_eq_A κ (edg 0 1 (Fin.zero_le 1) free01) 0 1 (Fin.zero_le 1)
      free01).symm.trans ?_)
    have sameEdge : horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.card_insert_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) free01 := by
      refine Subtype.ext (DFunLike.ext _ _ fun i => ?_)
      fin_cases i <;> rfl
    unfold ar
    rw [← sameEdge, hκ]
    rfl
  -- So the morphisms leaving the vertex `1` come from its universal property.
  let β : ∀ w, (1 : Fin (n + 3)) ≤ w → (F.obj (V κ 1) ⟶ F.obj (V κ w)) := fun w hw =>
    eqToHom (overV 1) ≫ H.map (homOfLE hw) ≫ eqToHom (overV w).symm
  have free0 : ∀ w : Fin (n + 3), ∃ q, q ≠ 0 ∧ q ≠ (0 : Fin (n + 3)) ∧ q ≠ w := fun w =>
    ⟨jOf w, jOf_ne_zero w, jOf_ne_zero w, jOf_ne w⟩
  have exRise : ∀ w (hw : (1 : Fin (n + 3)) ≤ w), ∃! r : V κ 1 ⟶ V κ w,
      A κ 0 1 (Fin.zero_le 1) free01 ≫ r = A κ 0 w (Fin.zero_le w) (free0 w) ∧
        F.map r = β w hw := by
    intro w hw
    refine cocart _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (overA _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (overA _ _ _ _).symm
    exact congrArg Arrow.mk (H.map_comp _ _).symm
  choose rise hrise using exRise
  -- The morphisms of the filling simplex, for all pairs of vertices.
  let N : ∀ v w : Fin (n + 3), v ≤ w → (V κ v ⟶ V κ w) := fun v w vw =>
    if v1 : v = 1 then eqToHom (congrArg (V κ) v1) ≫ rise w (v1 ▸ vw) ≫ 𝟙 _
    else A κ v w vw ⟨jOf w, jOf_ne_zero w, jOf_ne_of v1 vw, jOf_ne w⟩
  have N_one : ∀ w hw, N 1 w hw = rise w hw := fun w hw => by
    simp only [N, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have N_ne : ∀ v w vw (v1 : v ≠ 1), N v w vw =
      A κ v w vw ⟨jOf w, jOf_ne_zero w, jOf_ne_of v1 vw, jOf_ne w⟩ := fun v w vw v1 => by
    simp only [N, dif_neg v1]
  have N_eq_A : ∀ v w vw (q : Fin (n + 3)) (q0 : q ≠ 0) (qv : q ≠ v) (qw : q ≠ w),
      N v w vw = A κ v w vw ⟨q, q0, qv, qw⟩ := by
    intro v w vw q q0 qv qw
    by_cases v1 : v = 1
    · subst v1
      rw [N_one]
      refine ((hrise w vw).2 _ ⟨A_comp κ 0 1 w (Fin.zero_le 1) vw q q0 q0 qv qw,
        arrow_eq ((overA _ _ _ _).trans (arrow_conj _ _ _).symm)⟩).symm
    · rw [N_ne v w vw v1]
  have overN : ∀ v w vw, Arrow.mk (F.map (N v w vw)) = Arrow.mk (H.map (homOfLE vw)) := by
    intro v w vw
    by_cases v1 : v = 1
    · subst v1
      rw [N_one, (hrise w vw).1.2]
      exact arrow_conj _ _ _
    · rw [N_ne v w vw v1]
      exact overA _ _ _ _
  have from0 : ∀ w z (wz : w ≤ z), A κ 0 w (Fin.zero_le w) (free0 w) ≫ N w z wz =
      A κ 0 z (Fin.zero_le z) (free0 z) := by
    intro w z wz
    by_cases w1 : w = 1
    · subst w1
      rw [N_one]
      exact (hrise z wz).1.1
    · rw [N_ne w z wz w1]
      exact A_comp κ 0 w z _ wz (jOf z)
        (jOf_ne_zero z) (jOf_ne_zero z) (jOf_ne_of w1 wz) (jOf_ne z)
  -- These morphisms respect identities and composition.
  have N_id : ∀ v : Fin (n + 3), N v v le_rfl = 𝟙 (V κ v) := by
    intro v
    by_cases v1 : v = 1
    · subst v1
      rw [N_one]
      refine ((hrise 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
      simp only [β]
      erw [H.map_id]
      simp
    · rw [N_ne v v le_rfl v1]
      exact A_self κ v _
  have N_comp : ∀ (v w z : Fin (n + 3)) (vw : v ≤ w) (wz : w ≤ z),
      N v z (vw.trans wz) = N v w vw ≫ N w z wz := by
    intro v w z vw wz
    by_cases v1 : v = 1
    · subst v1
      rw [N_one, N_one]
      refine ((hrise z _).2 _ ⟨?_, ?_⟩).symm
      · rw [← Category.assoc, (hrise w vw).1.1]
        exact from0 w z wz
      · refine arrow_eq ?_
        rw [Functor.map_comp]
        refine (arrow_comp _ _ (H.map (homOfLE vw)) _ ?_ (overN w z wz)).trans ?_
        · rw [← N_one w vw]
          exact overN 1 w vw
        · exact (congrArg Arrow.mk (H.map_comp _ _).symm).trans (arrow_conj _ _ _).symm
    · by_cases w1 : w = 1
      · subst w1
        obtain rfl := eq_zero_of_le_one v1 vw
        rw [N_ne 0 z _ v1, N_ne 0 1 _ v1, N_one]
        exact (hrise z wz).1.1.symm
      · rw [N_ne v w vw v1, N_ne w z wz w1, N_ne v z _ v1]
        exact (A_comp κ v w z vw wz (jOf z) (jOf_ne_zero z)
          (jOf_ne_of v1 (vw.trans wz)) (jOf_ne_of w1 wz) (jOf_ne z)).symm
  let T : ComposableArrows C (n + 2) :=
    { obj := V κ
      map := fun {v w} φ => N v w (leOfHom φ)
      map_id := fun v => N_id v
      map_comp := fun {v w z} φ ψ => N_comp v w z (leOfHom φ) (leOfHom ψ) }
  refine CommSq.HasLift.mk'
    (CommSq.LiftStruct.mk ((SSet.yonedaEquiv (X := nerve C) (n := ⦋n + 2⦌)).symm T) ?_ ?_)
  · -- On the horn, `T` agrees with `κ`.
    ext k x
    obtain ⟨⟨m⟩⟩ := k
    obtain ⟨q, q0, hq⟩ := (mem_horn_iff_notMem_range _ _).1 x.2
    have miss : ∀ i, q ≠ x.1 i := fun i e => hq ⟨i, e.symm⟩
    change (_ : ComposableArrows C m) = _
    refine CategoryTheory.Functor.ext (fun i => (obj_eq κ x i).symm) (fun i j φ => ?_)
    obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (N_eq_A (x.1 i) (x.1 j) (stdSimplex.monotone_apply x.1 (leOfHom φ)) q q0 (miss i)
        (miss j))).trans (ar_eq_A κ x i j (leOfHom φ) ⟨q, q0, miss i, miss j⟩).symm)
    exact e
  · -- The image of `T` under `F` is `H`.
    apply SSet.yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (_ : ComposableArrows B (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun v => overV v) (fun v w φ => ?_)
    obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (overN v w (leOfHom φ))
    exact e

end Lift

section Transfer

/-- The map from `S` to its universe lift; one half of `S ≅ ULift S`. -/
def up (S : SSet.{0}) : S ⟶ uliftFunctor.{0}.obj S where
  app _ := TypeCat.ofHom ULift.up

/-- The map from the universe lift back to `S`; the other half of `S ≅ ULift S`. -/
def down (S : SSet.{0}) : uliftFunctor.{0}.obj S ⟶ S where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (S : SSet.{0}) : up S ≫ down S = 𝟙 S := rfl

theorem down_up (S : SSet.{0}) : down S ≫ up S = 𝟙 _ := rfl

theorem isCocartesianEdge_comp_up {S S' : SSet.{0}} (f : S ⟶ S') (ed : S _⦋1⦌)
    (cocart : IsCocartesianEdge f ed) : IsCocartesianEdge (f ≫ up S') ed := by
  intro m κ θ hκ square
  have lowered : κ ≫ f = Λ[m + 2, 0].ι ≫ θ ≫ down S' := by
    have key := congrArg (fun r => r ≫ down S') square.w
    simpa only [Category.assoc, up_down, Category.comp_id] using key
  obtain ⟨⟨fill⟩⟩ := cocart m κ (θ ≫ down S') hκ ⟨lowered⟩
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk fill.l fill.fac_left ?_)
  calc fill.l ≫ f ≫ up S' = (fill.l ≫ f) ≫ up S' := (Category.assoc _ _ _).symm
    _ = θ ≫ down S' ≫ up S' := by rw [fill.fac_right, Category.assoc]
    _ = θ := by rw [down_up, Category.comp_id]

end Transfer

end NerveLift

namespace ThinSSet

/-- The `k`-th vertex of a simplex of dimension `d`. -/
def vtx {A : SSet.{u}} {d : ℕ} (s : A _⦋d⦌) (k : Fin (d + 1)) : A _⦋0⦌ :=
  A.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ k).op s

theorem vtx_app {S S' : SSet.{u}} (p : S ⟶ S') {d : ℕ} (s : S _⦋d⦌) (k : Fin (d + 1)) :
    p.app _ (vtx s k) = vtx (p.app _ s) k := by
  unfold vtx
  exact NatTrans.naturality_apply p _ s

theorem vtx_map {S : SSet.{u}} {c d : ℕ} (r : ⦋c⦌ ⟶ ⦋d⦌) (s : S _⦋d⦌) (k : Fin (c + 1)) :
    vtx (S.map r.op s) k = vtx s (r.toOrderHom k) := by
  unfold vtx
  rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {S : SSet.{u}} (v : S _⦋0⦌) (k : Fin 1) : vtx v k = v := by
  obtain rfl : k = 0 := Subsingleton.elim k 0
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The constant edge sitting at a given vertex. -/
def degEdge {S : SSet.{u}} (v : S _⦋0⦌) : S _⦋1⦌ :=
  S.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {S : SSet.{u}} (v : S _⦋0⦌) (k : Fin 2) : vtx (degEdge v) k = v :=
  (vtx_map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) v k).trans (vtx_zero v _)

theorem yonedaEquiv_symm_app_vtx {S : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (k : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm k) = vtx s k := rfl

/-- We call `W` *separated* if two maps into `W` that agree on vertices are equal. -/
def Sep (W : SSet.{u}) : Prop :=
  ∀ ⦃S : SSet.{u}⦄ (p q : S ⟶ W), (∀ v : S _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {W : SSet.{u}} (sepW : Sep W) {d : ℕ} {s t : W _⦋d⦌}
    (agree : ∀ k, vtx s k = vtx t k) : s = t := by
  refine yonedaEquiv.symm.injective ?_
  refine sepW _ _ fun v => ?_
  rcases stdSimplex.obj₀Equiv.symm.surjective v with ⟨k, rfl⟩
  exact agree k

/-- Thinness of `W` with respect to a transitive relation `R` on its vertices: `W` is separated,
the endpoints of each edge are related by `R`, and a function on vertices which sends edges to
`R`-related pairs comes from a (necessarily unique) map into `W`. -/
structure Thin (W : SSet.{u}) where
  /-- The relation between vertices of `W`. -/
  R : W _⦋0⦌ → W _⦋0⦌ → Prop
  sep : Sep W
  rel (ed : W _⦋1⦌) : R (vtx ed 0) (vtx ed 1)
  trans {x y z : W _⦋0⦌} : R x y → R y z → R x z
  /-- The extension of a function on vertices to a map. -/
  lift {A : SSet.{u}} (ψ : A _⦋0⦌ → W _⦋0⦌)
    (hψ : ∀ ed : A _⦋1⦌, R (ψ (vtx ed 0)) (ψ (vtx ed 1))) : A ⟶ W
  lift_app {A : SSet.{u}} (ψ : A _⦋0⦌ → W _⦋0⦌)
    (hψ : ∀ ed : A _⦋1⦌, R (ψ (vtx ed 0)) (ψ (vtx ed 1))) (v : A _⦋0⦌) :
    (lift ψ hψ).app _ v = ψ v

theorem Thin.refl {W : SSet.{u}} (hW : Thin W) (v : W _⦋0⦌) : hW.R v v := by
  have loop := hW.rel (degEdge v)
  rwa [vtx_degEdge, vtx_degEdge] at loop

theorem Thin.rel_app {S W : SSet.{u}} (hW : Thin W) (p : S ⟶ W) (ed : S _⦋1⦌) :
    hW.R (p.app _ (vtx ed 0)) (p.app _ (vtx ed 1)) := by
  rw [vtx_app, vtx_app]
  exact hW.rel (p.app _ ed)

theorem nerve_vtx {J : Type u} [Preorder J] {d : ℕ} (s : (nerve J) _⦋d⦌) (k : Fin (d + 1)) :
    nerveEquiv (vtx s k) = s.obj k := rfl

theorem nerve_ext {J : Type u} [Preorder J] {d : ℕ} {s t : (nerve J) _⦋d⦌}
    (agree : ∀ k, s.obj k = t.obj k) : s = t := by
  refine _root_.CategoryTheory.Functor.ext agree fun _ _ _ => ?_
  exact Subsingleton.elim _ _

/-- The `d`-simplex of the nerve obtained by applying an edgewise monotone function to the
vertices of `s`. -/
def nerveLiftApp {J : Type u} [Preorder J] {S : SSet.{u}} (ψ : S _⦋0⦌ → J)
    (hψ : ∀ ed : S _⦋1⦌, ψ (vtx ed 0) ≤ ψ (vtx ed 1)) (d : ℕ) (s : S _⦋d⦌) :
    (nerve J) _⦋d⦌ :=
  Monotone.functor (f := fun k : Fin (d + 1) => ψ (vtx s k)) (fun k k' hk => by
    have key := hψ (S.map (SimplexCategory.mkOfLe k k' hk).op s)
    rw [vtx_map, vtx_map] at key
    exact key)

/-- Nerves of preorders are thin, for the order relation. -/
def thinNerve (J : Type u) [Preorder J] : Thin (nerve J) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep S p q hpq := by
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact nerve_ext fun k => by
      rw [← nerve_vtx, ← nerve_vtx, ← vtx_app, ← vtx_app, hpq]
  rel ed := leOfHom (ed.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {S} ψ hψ :=
    { app c := ↾fun s => nerveLiftApp (fun v => nerveEquiv (ψ v)) hψ c.unop.len s
      naturality := by
        rintro ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ r
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact nerve_ext fun k => by
          show nerveEquiv (ψ (vtx (S.map r.unop.op s) k)) = nerveEquiv (ψ (vtx s _))
          rw [vtx_map]
          rfl }
  lift_app ψ hψ v := by
    apply nerveEquiv.injective
    show nerveEquiv (ψ (vtx v 0)) = _
    exact congrArg (fun w => nerveEquiv (ψ w)) (vtx_zero v 0)

/-- The only vertex of `Δ[0]`. -/
abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt := by
  apply stdSimplex.obj₀Equiv.injective
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {S S' S'' : SSet.{u}} (p : S ⟶ S') (q : S' ⟶ S'')
    {c : SimplexCategoryᵒᵖ} (s : S.obj c) :
    (p ≫ q).app _ s = q.app _ (p.app _ s) := rfl

theorem const_app_zero {X S' : SSet.{u}} (w : S' _⦋0⦌) (v : X _⦋0⦌) :
    (const w : X ⟶ S').app _ v = w := vtx_zero w 0

theorem yonedaEquiv_symm_app_zero {S : SSet.{u}} (v : S _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) : (yonedaEquiv.symm v).app _ o = v := by
  obtain rfl := eq_pt o
  exact (yonedaEquiv_symm_app_vtx v 0).trans (vtx_zero v 0)

theorem yonedaEquiv_symm_comp' {S S' : SSet.{u}} {d : ℕ} (s : S _⦋d⦌) (p : S ⟶ S') :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  apply yonedaEquiv.injective
  simp only [yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The point `Δ[0]` is thin, for the relation that always holds. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {S} _ _ := stdSimplex.isTerminalObj₀.from S
  lift_app _ _ _ := Eq.trans (eq_pt _) (Eq.symm (eq_pt _))

theorem pullback_cond_app {S S' B : SSet.{u}} (p : S ⟶ B) (q : S' ⟶ B)
    {c : SimplexCategoryᵒᵖ} (z : (pullback p q).obj c) :
    p.app _ ((pullback.fst p q).app _ z) = q.app _ ((pullback.snd p q).app _ z) := by
  rw [← comp_app_apply, pullback.condition, comp_app_apply]

theorem pullback_ext' {S S' B : SSet.{u}} {f : S ⟶ B} {g : S' ⟶ B} {d : ℕ}
    {z z' : (pullback f g) _⦋d⦌}
    (eFst : (pullback.fst f g).app _ z = (pullback.fst f g).app _ z')
    (eSnd : (pullback.snd f g).app _ z = (pullback.snd f g).app _ z') : z = z' := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', eFst]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', eSnd]

/-- A compatible pair of vertices, regarded as a vertex of the pullback. -/
def pullbackVertex {S S' B : SSet.{u}} {f : S ⟶ B} {g : S' ⟶ B} (v : S _⦋0⦌)
    (w : S' _⦋0⦌) (agree : f.app _ v = g.app _ w) : (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (yonedaEquiv.symm v) (yonedaEquiv.symm w)
    (by rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', agree]))

theorem pullbackVertex_fst {S S' B : SSet.{u}} {f : S ⟶ B} {g : S' ⟶ B} (v : S _⦋0⦌)
    (w : S' _⦋0⦌) (agree : f.app _ v = g.app _ w) :
    (pullback.fst f g).app _ (pullbackVertex v w agree) = v := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {S S' B : SSet.{u}} {f : S ⟶ B} {g : S' ⟶ B} (v : S _⦋0⦌)
    (w : S' _⦋0⦌) (agree : f.app _ v = g.app _ w) :
    (pullback.snd f g).app _ (pullbackVertex v w agree) = w := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- If `S` and `S'` are thin and `B` is separated, then the pullback of `S` and `S'` over `B` is
thin, for the componentwise relation. -/
def thinPullback {S S' B : SSet.{u}} (p : S ⟶ B) (q : S' ⟶ B) (hS : Thin S) (hS' : Thin S')
    (sepB : Sep B) : Thin (pullback p q) where
  R z z' := hS.R ((pullback.fst p q).app _ z) ((pullback.fst p q).app _ z') ∧
    hS'.R ((pullback.snd p q).app _ z) ((pullback.snd p q).app _ z')
  sep A r r' hr := pullback.hom_ext
    (hS.sep _ _ fun v => by simp only [comp_app_apply, hr])
    (hS'.sep _ _ fun v => by simp only [comp_app_apply, hr])
  rel ed := ⟨hS.rel_app (pullback.fst p q) ed, hS'.rel_app (pullback.snd p q) ed⟩
  trans r r' := ⟨hS.trans r.1 r'.1, hS'.trans r.2 r'.2⟩
  lift ψ hψ := pullback.lift
    (hS.lift (fun v => (pullback.fst p q).app _ (ψ v)) fun ed => (hψ ed).1)
    (hS'.lift (fun v => (pullback.snd p q).app _ (ψ v)) fun ed => (hψ ed).2)
    (sepB _ _ fun v => by
      simp only [comp_app_apply, hS.lift_app, hS'.lift_app, pullback_cond_app])
  lift_app ψ hψ v := pullback_ext'
    (by rw [← comp_app_apply, pullback.lift_fst, hS.lift_app])
    (by rw [← comp_app_apply, pullback.lift_snd, hS'.lift_app])

theorem sep_tensor {S S' : SSet.{u}} (sepS : Sep S) (sepS' : Sep S') : Sep (S ⊗ S') := by
  intro A p q hpq
  refine CartesianMonoidalCategory.hom_ext _ _ (sepS _ _ fun v => ?_) (sepS' _ _ fun v => ?_)
  · simp only [comp_app_apply, hpq]
  · simp only [comp_app_apply, hpq]

/-- The simplex of `K ⊗ A` with components `x` and `s`. -/
abbrev pair {K A : SSet.{u}} {d : ℕ} (x : K _⦋d⦌) (s : A _⦋d⦌) : (K ⊗ A) _⦋d⦌ := (x, s)

theorem vtx_pair {L S : SSet.{u}} {d : ℕ} (x : L _⦋d⦌) (s : S _⦋d⦌) (j : Fin (d + 1)) :
    vtx (pair x s) j = pair (vtx x j) (vtx s j) := rfl

theorem whiskerLeft_app_pair {L S S' : SSet.{u}} (p : S ⟶ S') {d : ℕ} (x : L _⦋d⦌)
    (s : S _⦋d⦌) : (L ◁ p).app _ (pair x s) = pair x (p.app _ s) := rfl

/-- Data exhibiting `M` as an exponential `W^L`: maps into `M` correspond naturally to maps
`L ⊗ - ⟶ W`. -/
structure ExpData (M L W : SSet.{u}) where
  /-- The bijection between maps and their transposes. -/
  Φ {A : SSet.{u}} : (A ⟶ M) ≃ (L ⊗ A ⟶ W)
  nat {S S' : SSet.{u}} (p : S ⟶ S') (q : S' ⟶ M) : Φ (p ≫ q) = L ◁ p ≫ Φ q

namespace ExpData

variable {M L W : SSet.{u}} (D : ExpData M L W)

/-- The value at a vertex of `L` of a vertex of `W^L`. -/
def ev (x : L _⦋0⦌) (m : M _⦋0⦌) : W _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm m)).app _ (pair x pt)

theorem Φ_app {S : SSet.{u}} (p : S ⟶ M) (x : L _⦋0⦌) (v : S _⦋0⦌) :
    (D.Φ p).app _ (pair x v) = D.ev x (p.app _ v) := by
  unfold ev
  rw [← yonedaEquiv_symm_comp', D.nat, comp_app_apply, whiskerLeft_app_pair,
    yonedaEquiv_symm_app_zero]

theorem ext₀ (sepW : Sep W) {m m' : M _⦋0⦌} (agree : ∀ x, D.ev x m = D.ev x m') :
    m = m' := by
  refine yonedaEquiv.symm.injective ?_
  refine D.Φ.injective ?_
  refine sepW _ _ fun z => ?_
  rw [show z = pair z.1 z.2 from rfl, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero,
    yonedaEquiv_symm_app_zero, agree]

theorem rel_ev (hW : Thin W) (m : M _⦋0⦌) (ed : L _⦋1⦌) :
    hW.R (D.ev (vtx ed 0) m) (D.ev (vtx ed 1) m) := by
  have key := hW.rel_app (D.Φ (yonedaEquiv.symm m)) (pair ed (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at key
  exact key

/-- If `W` is thin then so is `W^L`, where vertices are compared pointwise. -/
def thin (hW : Thin W) : Thin M where
  R m m' := ∀ x, hW.R (D.ev x m) (D.ev x m')
  sep S p q hpq := D.Φ.injective (hW.sep _ _ fun z => by
    rw [show z = pair z.1 z.2 from rfl, D.Φ_app, D.Φ_app, hpq])
  rel ed x := by
    have key := hW.rel_app (D.Φ (𝟙 M)) (pair (degEdge x) ed)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at key
    exact key
  trans r r' x := hW.trans (r x) (r' x)
  lift {S} ψ hψ := D.Φ.symm (hW.lift (fun z : (L ⊗ S) _⦋0⦌ => D.ev z.1 (ψ z.2)) fun ed =>
    hW.trans (hψ ed.2 (vtx ed.1 0)) (D.rel_ev hW (ψ (vtx ed.2 1)) ed.1))
  lift_app ψ hψ v := D.ext₀ hW.sep fun x => by
    rw [← D.Φ_app, Equiv.apply_symm_apply, hW.lift_app]

/-- A map `L ⟶ W`, regarded as a vertex of `W^L`. -/
def vert (p : L ⟶ W) : M _⦋0⦌ := yonedaEquiv (D.Φ.symm (fst L Δ[0] ≫ p))

theorem ev_vert (p : L ⟶ W) (x : L _⦋0⦌) : D.ev x (D.vert p) = p.app _ x := by
  unfold ev vert
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom L W` is an exponential `W^L`. -/
def expIhom (L W : SSet.{u}) : ExpData ((ihom L).obj W) L W where
  Φ := Equiv.mk uncurry curry curry_uncurry uncurry_curry
  nat p q := uncurry_natural_left p q

/-- The simplicial hom `sHom L W` is an exponential `W^L`. -/
def expSHom (L W : SSet.{u}) : ExpData (sHom L W) L W where
  Φ {S} := (Functor.functorHomEquiv L W S).trans (Functor.homObjEquiv L W S)
  nat _ _ := rfl

theorem expIhom_ev {L W : SSet.{u}} (x : L _⦋0⦌) (m : ((ihom L).obj W) _⦋0⦌) :
    (expIhom L W).ev x m = ((ihom.ev L).app W).app _ (pair x m) := by
  unfold ExpData.ev
  change (uncurry (yonedaEquiv.symm m)).app _ (pair x pt) = _
  rw [uncurry_eq, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {L W : SSet.{u}} (x : L _⦋0⦌) (m : ((ihom L).obj W) _⦋0⦌) :
    (lift (const x) (𝟙 _) ≫ (ihom.ev L).app W).app _ m = (expIhom L W).ev x m := by
  refine Eq.trans ?_ (expIhom_ev x m).symm
  change ((ihom.ev L).app W).app _ (pair ((const x).app _ m) m) = _
  rw [const_app_zero]

/-- Related vertices `v`, `w` of a thin simplicial set are joined by an edge `v ⟶ w`. -/
def edgeMap {W : SSet.{u}} (hW : Thin W) {v w : W _⦋0⦌} (r : hW.R v w) : Δ[1] ⟶ W :=
  hW.lift (fun c => if stdSimplex.obj₀Equiv c = 0 then v else w) fun ed => by
    have ends : stdSimplex.obj₀Equiv (vtx ed 0) ≤ stdSimplex.obj₀Equiv (vtx ed 1) :=
      stdSimplex.monotone_apply ed (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx ed 0) = k at *
    generalize stdSimplex.obj₀Equiv (vtx ed 1) = k' at *
    fin_cases k <;> fin_cases k' <;> simp_all [hW.refl]

theorem edgeMap_zero {W : SSet.{u}} (hW : Thin W) {v w : W _⦋0⦌} (r : hW.R v w) :
    (edgeMap hW r).app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
  rw [edgeMap, hW.lift_app]
  exact if_pos (Equiv.apply_symm_apply _ _)

theorem edgeMap_one {W : SSet.{u}} (hW : Thin W) {v w : W _⦋0⦌} (r : hW.R v w) :
    (edgeMap hW r).app _ (stdSimplex.obj₀Equiv.symm 1) = w := by
  rw [edgeMap, hW.lift_app]
  exact if_neg (by rw [Equiv.apply_symm_apply]; decide)

/-- A vertex of a thin simplicial set that is related to every vertex is an initial vertex. -/
theorem isHomInitial_of_thin {W : SSet.{u}} (hW : Thin W) (b : W _⦋0⦌)
    (least : ∀ v, hW.R b v) : IsHomInitial W b := fun t => by
  let D := expIhom Δ[1] W
  let ends : (ihom Δ[1]).obj W ⟶ W ⊗ W :=
    lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app W)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app W)
  let target : Δ[0] ⟶ W ⊗ W := lift (const b) (const t)
  change trivialFibrations (toUnit (pullback ends target))
  -- both legs of the pullback, computed on vertices
  have ends_app (m : ((ihom Δ[1]).obj W) _⦋0⦌) : ends.app _ m =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) m) (D.ev (stdSimplex.obj₀Equiv.symm 1) m) :=
    Prod.ext (lift_const_ev_app _ m) (lift_const_ev_app _ m)
  have target_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : target.app _ o = pair b t :=
    Prod.ext (@const_app_zero Δ[0] W b o) (@const_app_zero Δ[0] W t o)
  have thinFibre : Thin (pullback ends target) :=
    thinPullback _ _ (D.thin hW) thinPoint (sep_tensor hW.sep hW.sep)
  -- a vertex of the pullback is an edge from `b` to `t`
  have both (z : (pullback ends target) _⦋0⦌) :
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends target).app _ z))
        (D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends target).app _ z)) = pair b t :=
    (ends_app ((pullback.fst ends target).app _ z)).symm.trans
      ((pullback_cond_app ends target z).trans (target_app _))
  have src (z : (pullback ends target) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends target).app _ z) = b := by
    have ez := both z
    exact congrArg Prod.fst ez
  have tgt (z : (pullback ends target) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends target).app _ z) = t := by
    have ez := both z
    exact congrArg Prod.snd ez
  -- hence there is at most one such vertex
  have unique (z z' : (pullback ends target) _⦋0⦌) : z = z' := by
    refine pullback_ext' (D.ext₀ hW.sep fun x => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨e, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    fin_cases e
    · exact (src z).trans (src z').symm
    · exact (tgt z).trans (tgt z').symm
  -- and there is one, given by the relation `b ≤ t`
  let arrow := edgeMap hW (least t)
  have arrow_src : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert arrow) = b := by
    rw [D.ev_vert, edgeMap_zero]
  have arrow_tgt : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert arrow) = t := by
    rw [D.ev_vert, edgeMap_one]
  let z₀ : (pullback ends target) _⦋0⦌ := pullbackVertex (D.vert arrow) pt (by
    rw [ends_app, target_app, arrow_src, arrow_tgt])
  have term : IsTerminal (pullback ends target) := IsTerminal.ofUniqueHom
    (fun S => thinFibre.lift (fun _ => z₀) fun _ => thinFibre.refl _)
    fun S m => thinFibre.sep _ _ fun v => unique _ _
  have iso : IsIso (toUnit (pullback ends target)) :=
    ⟨⟨term.from _, term.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {M L W S : SSet.{u}} (D : ExpData M L W) (p : L ⊗ S ⟶ W)
    (x : L _⦋0⦌) (v : S _⦋0⦌) :
    D.ev x ((D.Φ.symm p).app _ v) = p.app _ (pair x v) := by
  have key := D.Φ_app (D.Φ.symm p) x v
  rw [Equiv.apply_symm_apply] at key
  exact key.symm

theorem expIhom_ev_map {L W W' : SSet.{u}} (p : W ⟶ W') (x : L _⦋0⦌)
    (m : ((ihom L).obj W) _⦋0⦌) :
    (expIhom L W').ev x (((ihom L).map p).app _ m) = p.app _ ((expIhom L W).ev x m) := by
  have square := NatTrans.congr_app (ihom.ev_naturality L p) (op ⦋0⦌)
  rw [expIhom_ev, expIhom_ev]
  exact ConcreteCategory.congr_hom square (pair (A := (ihom L).obj W) x m)

theorem evS_evVertex (W : SSet.{u}) (e : Fin 2) (m : (sHom Δ[1] W) _⦋0⦌) :
    (expSHom Δ[0] W).ev pt ((W.evVertex e).app _ m) =
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm e) m := by
  have unfolded : (expSHom Δ[0] W).ev pt ((W.evVertex e).app _ m) = (expSHom Δ[1] W).ev
      ((const (stdSimplex.obj₀Equiv.symm e) : Δ[0] ⟶ Δ[1]).app _ pt) m := rfl
  rw [unfolded, const_app_zero]

theorem evS_toE (W : SSet.{u}) (v : W _⦋0⦌) :
    (expSHom Δ[0] W).ev pt (W.toEHomStdSimplexZero.app _ v) = v := by
  obtain ⟨φ, hφ⟩ : ∃ φ : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] W).ev pt (W.toEHomStdSimplexZero.app _ v) = W.map φ v := ⟨_, rfl⟩
  have φ_id : φ = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hφ, φ_id, Functor.map_id_apply]

section Cocone

variable {L W : SSet.{u}} (f : L ⟶ W)

theorem cocone_leg (z : (coconeSpace f) _⦋0⦌) (x : L _⦋0⦌) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom L _).ev x (coconeLegs z)) = f.app _ x ∧
      (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom L _).ev x (coconeLegs z)) = coconeApex z := by
  have glue := pullback_cond_app _ _ z
  have diag : diagramVertex (f ≫ W.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] W)).vert (f ≫ W.toEHomStdSimplexZero) := rfl
  constructor
  · have start : ((ihom L).map (W.evVertex 0)).app _ (coconeLegs z) =
        (const (diagramVertex (f ≫ W.toEHomStdSimplexZero))).app _ (coconeApex z) :=
      congrArg Prod.fst glue
    have start_x := congrArg (fun m => (expSHom Δ[0] W).ev pt ((expIhom L _).ev x m)) start
    dsimp only at start_x
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, diag,
      ExpData.ev_vert, comp_app_apply, evS_toE] at start_x
    exact start_x
  · have finish : ((ihom L).map (W.evVertex 1)).app _ (coconeLegs z) =
        ((expIhom L (sHom Δ[0] W)).Φ.symm (snd L W ≫ W.toEHomStdSimplexZero)).app _
          (coconeApex z) :=
      congrArg Prod.snd glue
    have finish_x := congrArg (fun m => (expSHom Δ[0] W).ev pt ((expIhom L _).ev x m)) finish
    dsimp only at finish_x
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at finish_x
    exact finish_x.trans (evS_toE W _)

variable (hW : Thin W)

/-- If `W` is thin, then so is the space of cocones under any diagram in `W`. -/
def thinCocone : Thin (coconeSpace f) :=
  thinPullback _ _ ((expIhom L _).thin ((expSHom Δ[1] W).thin hW)) hW
    (sep_tensor ((expIhom L _).thin ((expSHom Δ[0] W).thin hW)).sep
      ((expIhom L _).thin ((expSHom Δ[0] W).thin hW)).sep)

/-- For thin `W`, two cocones are related as soon as their apexes are. -/
theorem thinCocone_rel (z z' : (coconeSpace f) _⦋0⦌)
    (r : hW.R (coconeApex z) (coconeApex z')) : (thinCocone f hW).R z z' := by
  refine ⟨fun x o => ?_, r⟩
  obtain ⟨e, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
  change hW.R ((expSHom Δ[1] W).ev _ ((expIhom L _).ev x (coconeLegs z)))
    ((expSHom Δ[1] W).ev _ ((expIhom L _).ev x (coconeLegs z')))
  obtain rfl | rfl : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  · rw [(cocone_leg f z x).1, (cocone_leg f z' x).1]
    exact hW.refl _
  · rw [(cocone_leg f z x).2, (cocone_leg f z' x).2]
    exact r

/-- For thin `W`, a cocone is a colimit once its apex is related to the apex of each cocone. -/
theorem isColimitCocone_of_thin (z : (coconeSpace f) _⦋0⦌)
    (least : ∀ z' : (coconeSpace f) _⦋0⦌, hW.R (coconeApex z) (coconeApex z')) :
    IsColimitCocone z := by
  have below (z' : (coconeSpace f) _⦋0⦌) : (thinCocone f hW).R z z' :=
    thinCocone_rel f hW z z' (least z')
  exact isHomInitial_of_thin (thinCocone f hW) z below

variable (a : W _⦋0⦌) (above : ∀ x : L _⦋0⦌, hW.R (f.app _ x) a)

/-- The family of edges `f x ⟶ a`, for a vertex `a` above the whole diagram `f`. -/
def legsMap : L ⟶ sHom Δ[1] W :=
  ((expSHom Δ[1] W).thin hW).lift (fun x => (expSHom Δ[1] W).vert (edgeMap hW (above x)))
    fun ed o => by
      obtain ⟨e, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
      obtain rfl | rfl : e = 0 ∨ e = 1 := by fin_cases e <;> simp
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_zero, edgeMap_zero]
        exact hW.rel_app f ed
      · rw [ExpData.ev_vert, ExpData.ev_vert, edgeMap_one, edgeMap_one]
        exact hW.refl a

theorem legsMap_ev (x : L _⦋0⦌) (e : Fin 2) :
    (expSHom Δ[1] W).ev (stdSimplex.obj₀Equiv.symm e)
        ((expIhom L _).ev x ((expIhom L _).vert (legsMap f hW a above))) =
      if e = 0 then f.app _ x else a := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  obtain rfl | rfl : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  · exact edgeMap_zero hW (above x)
  · exact edgeMap_one hW (above x)

theorem mkCocone_cond :
    (lift ((ihom L).map (W.evVertex 0)) ((ihom L).map (W.evVertex 1))).app _
        ((expIhom L _).vert (legsMap f hW a above)) =
      (lift (const (diagramVertex (f ≫ W.toEHomStdSimplexZero)))
        (curry (snd L W ≫ W.toEHomStdSimplexZero))).app _ a := by
  have diag : diagramVertex (f ≫ W.toEHomStdSimplexZero) =
      (expIhom L (sHom Δ[0] W)).vert (f ≫ W.toEHomStdSimplexZero) := rfl
  refine Prod.ext ?_ ?_
  -- the legs start at the diagram
  · change ((ihom L).map (W.evVertex 0)).app _ ((expIhom L _).vert (legsMap f hW a above)) =
      (const (diagramVertex (f ≫ W.toEHomStdSimplexZero))).app _ a
    refine (expIhom L _).ext₀ ((expSHom Δ[0] W).thin hW).sep fun x => ?_
    refine (expSHom Δ[0] W).ext₀ hW.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, legsMap_ev,
      const_app_zero, diag, ExpData.ev_vert, comp_app_apply, evS_toE]
    rfl
  -- the legs end at `a`
  · change ((ihom L).map (W.evVertex 1)).app _ ((expIhom L _).vert (legsMap f hW a above)) =
      ((expIhom L (sHom Δ[0] W)).Φ.symm (snd L W ≫ W.toEHomStdSimplexZero)).app _ a
    refine (expIhom L _).ext₀ ((expSHom Δ[0] W).thin hW).sep fun x => ?_
    refine (expSHom Δ[0] W).ext₀ hW.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex,
      legsMap_ev, ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl

/-- For thin `W`, a vertex `a` to which every `f x` is related is the apex of this cocone. -/
def mkCocone : (coconeSpace f) _⦋0⦌ :=
  pullbackVertex ((expIhom L _).vert (legsMap f hW a above)) a (mkCocone_cond f hW a above)

theorem coconeApex_mkCocone : coconeApex (mkCocone f hW a above) = a :=
  pullbackVertex_snd _ _ _

end Cocone

theorem vtx_yonedaEquiv {S : SSet.{u}} {d : ℕ} (p : Δ[d] ⟶ S) (j : Fin (d + 1)) :
    vtx (yonedaEquiv p) j = p.app _ (stdSimplex.obj₀Equiv.symm j) := by
  refine (yonedaEquiv_symm_app_vtx _ j).symm.trans ?_
  rw [Equiv.symm_apply_apply]

/-- The face `δ 1` of an edge is the vertex it starts from. -/
theorem δ_one_eq_vtx {W : SSet.{u}} (ed : W _⦋1⦌) : W.δ 1 ed = vtx ed 0 := by
  change W.map (SimplexCategory.δ 1).op ed = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The face `δ 0` of an edge is the vertex it arrives at. -/
theorem δ_zero_eq_vtx {W : SSet.{u}} (ed : W _⦋1⦌) : W.δ 0 ed = vtx ed 1 := by
  change W.map (SimplexCategory.δ 0).op ed = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- For thin `W`, each vertex of the diagram is related to the apex of any cocone. -/
theorem rel_coconeApex {L W : SSet.{u}} {f : L ⟶ W} (hW : Thin W)
    (z : (coconeSpace f) _⦋0⦌) (x : L _⦋0⦌) : hW.R (f.app _ x) (coconeApex z) := by
  obtain ⟨leg₀, leg₁⟩ := cocone_leg f z x
  have along := ExpData.rel_ev (expSHom Δ[1] W) hW ((expIhom L _).ev x (coconeLegs z))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at along
  erw [leg₀, leg₁] at along
  exact along

/-- For thin `W`, a relation between the apexes of `z` and `z'` yields an edge `z ⟶ z'` in the
space of cocones. -/
def coconeEdge {L W : SSet.{u}} {f : L ⟶ W} (hW : Thin W) (z z' : (coconeSpace f) _⦋0⦌)
    (r : hW.R (coconeApex z) (coconeApex z')) : (coconeSpace f) _⦋1⦌ :=
  yonedaEquiv (edgeMap (thinCocone f hW) (thinCocone_rel f hW z z' r))

theorem coconeEdge_src {L W : SSet.{u}} {f : L ⟶ W} (hW : Thin W)
    (z z' : (coconeSpace f) _⦋0⦌) (r : hW.R (coconeApex z) (coconeApex z')) :
    (coconeSpace f).δ 1 (coconeEdge hW z z' r) = z :=
  (δ_one_eq_vtx (coconeEdge hW z z' r)).trans (by
    rw [coconeEdge, vtx_yonedaEquiv, edgeMap_zero])

theorem coconeEdge_tgt {L W : SSet.{u}} {f : L ⟶ W} (hW : Thin W)
    (z z' : (coconeSpace f) _⦋0⦌) (r : hW.R (coconeApex z) (coconeApex z')) :
    (coconeSpace f).δ 0 (coconeEdge hW z z' r) = z' :=
  (δ_zero_eq_vtx (coconeEdge hW z z' r)).trans (by
    rw [coconeEdge, vtx_yonedaEquiv, edgeMap_one])

end ThinSSet

namespace Aux

theorem pullback_cond_elt {S S' B : SSet.{u}} {p : S ⟶ B} {q : S' ⟶ B}
    {c : SimplexCategoryᵒᵖ} (z : (pullback p q).obj c) :
    p.app _ ((pullback.fst p q).app _ z) = q.app _ ((pullback.snd p q).app _ z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := p) (g := q)) c) z

theorem isCocartesianEdge_id' {S : SSet.{u}} (ed : S _⦋1⦌) : IsCocartesianEdge (𝟙 S) ed :=
  fun _ _ low _ sq =>
    ⟨⟨⟨low, sq.w.symm.trans (Category.comp_id _), Category.comp_id _⟩⟩⟩

theorem mem_largestWith_zero {S : SSet.{u}} {P : S _⦋0⦌ → Prop} {v : S _⦋0⦌} (hv : P v) :
    v ∈ (Subcomplex.largestWith S 0 P).obj (op ⦋0⦌) := by
  suffices sub : Subcomplex.ofSimplex v ≤ Subcomplex.largestWith S 0 P from
    sub _ (Subcomplex.mem_ofSimplex_obj v)
  refine le_sSup fun w hw => ?_
  rw [Subcomplex.mem_ofSimplex_obj_iff] at hw
  obtain ⟨φ, rfl⟩ := hw
  obtain rfl : φ = 𝟙 _ := Subsingleton.elim _ _
  simp only [Functor.map_id_apply, op_id]
  exact hv

/-- A map `G : L ⟶ W` compatible with the projections to `B`, seen as a vertex of
`Fun_B(L, W)`. -/
def vertexOfHom {L B W : SSet.{u}} {p : L ⟶ B} {q : W ⟶ B} (G : L ⟶ W)
    (hG : G ≫ q = p) : (relativeFunctorSpace p q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst L Δ[0] ≫ G)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
      Equiv.symm_apply_apply, ← curry_natural_right, Category.assoc, hG]))

theorem toHom_vertexOfHom {L B W : SSet.{u}} {p : L ⟶ B} {q : W ⟶ B} (G : L ⟶ W)
    (hG : G ≫ q = p) : relativeFunctorSpace.toHom (vertexOfHom G hG) = G := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- To lie in `largestWith S 1 P` it is enough that each edge of the simplex
satisfies `P`. -/
theorem mem_largestWith {S : SSet.{u}} {P : S _⦋1⦌ → Prop} {d : ℕ} {s : S _⦋d⦌}
    (hs : ∀ φ : ⦋1⦌ ⟶ ⦋d⦌, P (S.map φ.op s)) :
    s ∈ (Subcomplex.largestWith S 1 P).obj (op ⦋d⦌) := by
  -- the simplices whose edges all satisfy `P` form a subcomplex
  let good : S.Subcomplex :=
    { obj := fun c => {t | ∀ φ : ⦋1⦌ ⟶ c.unop, P (S.map φ.op t)}
      map := fun {c c'} r t ht φ => by
        have edge := ht (φ ≫ r.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at edge }
  have good_mem : good ∈ Set.ofPred fun B : S.Subcomplex => ∀ t ∈ B.obj (op ⦋1⦌), P t :=
    fun t ht => by simpa using ht (𝟙 _)
  have good_le : good ≤ Subcomplex.largestWith S 1 P := le_sSup good_mem
  exact good_le (op ⦋d⦌) hs

/-- The edges belonging to `largestWith S 1 P` all satisfy `P`. -/
theorem of_mem_largestWith {S : SSet.{u}} {P : S _⦋1⦌ → Prop} {ed : S _⦋1⦌}
    (hed : ed ∈ (Subcomplex.largestWith S 1 P).obj (op ⦋1⦌)) : P ed := by
  simp only [Subcomplex.largestWith] at hed
  obtain ⟨_, ⟨B, allP, rfl⟩, inB⟩ := by simpa using hed
  exact allP ed inB

end Aux

namespace Model

open NerveLift ThinSSet Aux

/-- The pushforward of a tuple along a based map: each entry is the maximum over its fibre. -/
def push {S T : FinPointed} (φ : S ⟶ T) (w : Fin S → ℕ) (t : Fin T) : ℕ :=
  Finset.univ.sup fun s : Fin S => if φ.hom.toFun (some s) = some t then w s else 0

theorem push_le_iff {S T : FinPointed} (φ : S ⟶ T) (w : Fin S → ℕ) (t : Fin T) (bd : ℕ) :
    push φ w t ≤ bd ↔ ∀ s, φ.hom.toFun (some s) = some t → w s ≤ bd := by
  unfold push
  rw [Finset.sup_le_iff]
  constructor
  · intro all s hs
    have at_s := all s (Finset.mem_univ s)
    rwa [if_pos hs] at at_s
  · intro all s _
    split_ifs with hs
    · exact all s hs
    · exact Nat.zero_le bd

theorem le_push {S T : FinPointed} (φ : S ⟶ T) (w : Fin S → ℕ) {i : Fin S} {j : Fin T}
    (hs : φ.hom.toFun (some i) = some j) : w i ≤ push φ w j :=
  (push_le_iff φ w j (push φ w j)).1 le_rfl i hs

theorem push_id (S : FinPointed) (w : Fin S → ℕ) : push (𝟙 S) w = w := by
  funext t
  apply le_antisymm
  · rw [push_le_iff]
    intro s hs
    have same : s = t := Option.some_injective _ hs
    exact (congrArg w same).le
  · exact le_push (𝟙 S) w rfl

theorem push_comp {S T U : FinPointed} (φ : S ⟶ T) (ψ : T ⟶ U) (w : Fin S → ℕ) :
    push (φ ≫ ψ) w = push ψ (push φ w) := by
  funext r
  apply le_antisymm
  · rw [push_le_iff]
    intro s hs
    change ψ.hom.toFun (φ.hom.toFun (some s)) = some r at hs
    have base : ψ.hom.toFun none = none := ψ.hom.map_point
    cases ht : φ.hom.toFun (some s) with
    | none =>
      rw [ht, base] at hs
      exact absurd hs (by simp)
    | some t =>
      rw [ht] at hs
      exact le_trans (le_push φ w ht) (le_push ψ (push φ w) hs)
  · rw [push_le_iff]
    intro t ht
    rw [push_le_iff]
    intro s hs
    refine le_push (φ ≫ ψ) w ?_
    change ψ.hom.toFun (φ.hom.toFun (some s)) = some r
    rw [hs, ht]

theorem push_mono {S T : FinPointed} (φ : S ⟶ T) {w w' : Fin S → ℕ} (hw : w ≤ w') :
    push φ w ≤ push φ w' :=
  fun t => (push_le_iff φ w t _).2 fun s hs => le_trans (hw s) (le_push φ w' hs)

theorem push_const_le {S T : FinPointed} (φ : S ⟶ T) {i i' : ℕ} (hi : i ≤ i') :
    push φ (fun _ => i) ≤ fun _ => i' :=
  fun t => (push_le_iff φ _ t i').2 fun _ _ => hi

theorem push_const_eq {S T : FinPointed} (φ : S ⟶ T) (i : ℕ)
    (onto : ∀ t : Fin T, ∃ s, φ.hom.toFun (some s) = some t) :
    push φ (fun _ => i) = fun _ => i := by
  refine le_antisymm (push_const_le φ le_rfl) fun t => ?_
  obtain ⟨s, hs⟩ := onto t
  exact le_push φ (fun _ => i) hs

/-- An object of the total category `∫ F`: a finite pointed set `⟨n⟩` together with an element
of `ℕⁿ`. -/
structure Tot : Type where
  /-- The finite pointed set below the object. -/
  X : FinPointed
  /-- The natural numbers attached to its non-base points. -/
  a : Fin X → ℕ

instance : Category.{0} Tot where
  Hom s t := {φ : s.X ⟶ t.X // push φ s.a ≤ t.a}
  id s := ⟨𝟙 _, (push_id s.X s.a).le⟩
  comp φ ψ := ⟨φ.1 ≫ ψ.1, by
    rw [push_comp]
    exact le_trans (push_mono ψ.1 φ.2) ψ.2⟩
  id_comp := fun _ => Subtype.ext <| Category.id_comp _
  comp_id := fun _ => Subtype.ext <| Category.comp_id _
  assoc := fun _ _ _ => Subtype.ext <| Category.assoc _ _ _

theorem Tot.comp_val {r s t : Tot} (φ : r ⟶ s) (ψ : s ⟶ t) :
    (φ ≫ ψ).1 = φ.1 ≫ ψ.1 := rfl

theorem Tot.id_val (t : Tot) :
    (𝟙 t : t ⟶ t).1 = 𝟙 t.X := rfl

/-- The projection `∫ F ⟶ Fin∗`, forgetting the tuple. -/
def π : Tot ⥤ FinPointed where
  obj t := t.X
  map φ := φ.1

theorem eqToHom_val {s t : Tot} (e : s = t) :
    (eqToHom e).1 = eqToHom (congrArg Tot.X e) := by
  cases e
  rfl

/-- The simplicial set `C^⊗`, namely the nerve `N(∫ F)`. -/
abbrev C : SSet.{0} :=
  nerve Tot

/-- The simplicial set `O^⊗`, namely the nerve `N(Fin∗)`. -/
abbrev O : SSet.{0} :=
  finPointedNerve.{0}

/-- The structure map `p : C^⊗ ⟶ N(Fin∗)`, induced by the projection. -/
abbrev p : C ⟶ O :=
  nerveMap π ≫ up (nerve FinPointed)

/-- If `φ_! a` equals `b`, then `φ : (X, a) ⟶ (Y, b)` is strongly coCartesian. -/
theorem isStrongCocart_of_eq {s t : Tot} (φ : s ⟶ t) (e : push φ.1 s.a = t.a) :
    IsStrongCocart π φ := by
  intro r ψ β hβ
  change t.X ⟶ r.X at β
  have fac : φ.1 ≫ β = ψ.1 := hβ
  have bound : push β t.a ≤ r.a := by
    rw [← e, ← push_comp, fac]
    exact ψ.2
  refine ⟨⟨β, bound⟩, ⟨Subtype.ext fac, rfl⟩, ?_⟩
  rintro β' ⟨-, hβ'⟩
  exact Subtype.ext hβ'

theorem isCocartesianEdge_of_eq (E : C _⦋1⦌)
    (e : push (E.map' 0 1).1 (E.obj 0).a = (E.obj 1).a) :
    IsCocartesianEdge p E := by
  obtain ⟨s, t, φ, rfl⟩ := ComposableArrows.mk₁_surjective E
  have strong : IsStrongCocart π φ := isStrongCocart_of_eq φ e
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ strong)

/-- Two simplices of `N(∫ F)` agree once their objects and their projections to `N(Fin∗)` do. -/
theorem tot_ext {d : ℕ} {E E' : ComposableArrows Tot d} (ho : ∀ k, E.obj k = E'.obj k)
    (below : E ⋙ π = E' ⋙ π) : E = E' := by
  refine CategoryTheory.Functor.ext ho fun s t φ => Subtype.ext ?_
  have hφ := Functor.congr_hom below φ
  simp only [Functor.comp_map, eqToHom_map] at hφ
  rw [Tot.comp_val, eqToHom_val, Tot.comp_val, eqToHom_val]
  exact hφ

/-- The simplex of `N(∫ F)` lying over `E` whose `k`-th tuple is constant with value `c k`. -/
def labelSimplex {d : ℕ} (E : ComposableArrows FinPointed d) (c : Fin (d + 1) → ℕ)
    (hc : Monotone c) : ComposableArrows Tot d where
  obj k := ⟨E.obj k, fun _ => c k⟩
  map {s t} φ := ⟨E.map φ, push_const_le _ (hc (leOfHom φ))⟩
  map_id k := Subtype.ext (E.map_id k)
  map_comp φ ψ := Subtype.ext (E.map_comp φ ψ)

theorem labelSimplex_π {d : ℕ} (E : ComposableArrows FinPointed d) (c : Fin (d + 1) → ℕ)
    (hc : Monotone c) : labelSimplex E c hc ⋙ π = E :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
    simp
    rfl)

theorem tot_mk_congr {S S' : FinPointed} (e : S = S') {i i' : ℕ} (ei : i = i') :
    (⟨S, fun _ => i⟩ : Tot) = ⟨S', fun _ => i'⟩ := by
  cases e
  cases ei
  rfl

theorem labelSimplex_congr {d : ℕ} (E : ComposableArrows FinPointed d)
    {c c' : Fin (d + 1) → ℕ} {hc : Monotone c} {hc' : Monotone c'} (e : c = c') :
    labelSimplex E c hc = labelSimplex E c' hc' := by
  cases e
  rfl

variable {K : SSet.{0}}

theorem label_mono (c : K _⦋0⦌ → ℕ) (hc : ∀ ed : K _⦋1⦌, c (vtx ed 0) ≤ c (vtx ed 1))
    {d : ℕ} (s : K _⦋d⦌) : Monotone fun k : Fin (d + 1) => c (vtx s k) := by
  intro k k' hk
  have along := hc (K.map (SimplexCategory.mkOfLe k k' hk).op s)
  rw [vtx_map, vtx_map] at along
  exact along

/-- The lift `K ⟶ N(∫ F)` of `γ : K ⟶ N(Fin∗)` that puts the constant tuple with value `c v`
on each vertex `v`. -/
def liftLabel (γ : K ⟶ O) (c : K _⦋0⦌ → ℕ)
    (hc : ∀ ed : K _⦋1⦌, c (vtx ed 0) ≤ c (vtx ed 1)) : K ⟶ C where
  app n := ↾fun s => labelSimplex (γ.app _ s).down (fun k => c (vtx (d := n.unop.len) s k))
    (label_mono c hc s)
  naturality := by
    rintro ⟨⟨d⟩⟩ ⟨⟨d'⟩⟩ ⟨φ⟩
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    have nat := NatTrans.naturality_apply γ φ.op s
    refine tot_ext (fun k => ?_) ?_
    · exact tot_mk_congr (congrArg (fun y => y.down.obj k) nat) (congrArg c (vtx_map φ s k))
    · exact (labelSimplex_π _ _ (label_mono c hc _)).trans ((congrArg ULift.down nat).trans
        (congrArg (fun E : ComposableArrows FinPointed d => (nerve FinPointed).map φ.op E)
          (labelSimplex_π _ _ (label_mono c hc s))).symm)

theorem liftLabel_app {γ : K ⟶ O} {c : K _⦋0⦌ → ℕ}
    {hc : ∀ ed : K _⦋1⦌, c (vtx ed 0) ≤ c (vtx ed 1)} {d : ℕ} (s : K _⦋d⦌) :
    (liftLabel γ c hc).app _ s =
      labelSimplex (γ.app _ s).down (fun k => c (vtx s k)) (label_mono c hc s) := rfl

theorem liftLabel_p (γ : K ⟶ O) (c : K _⦋0⦌ → ℕ)
    (hc : ∀ ed : K _⦋1⦌, c (vtx ed 0) ≤ c (vtx ed 1)) : liftLabel γ c hc ≫ p = γ := by
  ext ⟨⟨d⟩⟩ s
  exact congrArg ULift.up (labelSimplex_π _ _ (label_mono c hc s))

theorem comp_liftLabel {K' : SSet.{0}} (ρ : K' ⟶ K) (γ : K ⟶ O) (c : K _⦋0⦌ → ℕ)
    (hc : ∀ ed : K _⦋1⦌, c (vtx ed 0) ≤ c (vtx ed 1)) :
    ρ ≫ liftLabel γ c hc = liftLabel (ρ ≫ γ) (fun v => c (ρ.app _ v)) (fun ed => by
      simpa only [vtx_app] using hc (ρ.app _ ed)) := by
  ext ⟨⟨d⟩⟩ s
  refine @labelSimplex_congr _ _ _ _ (label_mono c hc _)
    (label_mono (fun v => c (ρ.app _ v))
      (fun ed => by simpa only [vtx_app] using hc (ρ.app _ ed)) s)
    (funext fun k => (congrArg c (vtx_app ρ s k)).symm)

theorem liftLabel_congr {γ γ' : K ⟶ O} (e : γ = γ') (c : K _⦋0⦌ → ℕ)
    (hc : ∀ ed : K _⦋1⦌, c (vtx ed 0) ≤ c (vtx ed 1)) :
    liftLabel γ c hc = liftLabel γ' c hc := by
  cases e
  rfl

theorem liftLabel_congr' (γ : K ⟶ O) {c c' : K _⦋0⦌ → ℕ} (e : c = c')
    (hc : ∀ ed : K _⦋1⦌, c (vtx ed 0) ≤ c (vtx ed 1))
    (hc' : ∀ ed : K _⦋1⦌, c' (vtx ed 0) ≤ c' (vtx ed 1)) :
    liftLabel γ c hc = liftLabel γ c' hc' := by
  cases e
  rfl

/-- Two maps into `N(∫ F)` agree once they agree on vertices and after projecting to
`N(Fin∗)`. -/
theorem hom_ext_C {α β : K ⟶ C} (below : α ≫ p = β ≫ p)
    (onVtx : ∀ v : K _⦋0⦌, α.app _ v = β.app _ v) : α = β := by
  ext ⟨⟨d⟩⟩ s
  refine tot_ext (fun k => ?_) ?_
  · have at_k := congrArg (fun y : C _⦋0⦌ => y.obj 0) (onVtx (vtx s k))
    rw [vtx_app, vtx_app] at at_k
    exact at_k
  · exact congrArg ULift.down (congrFun (congrArg (fun χ => χ.app (op ⦋d⦌)) below) s)

/-- The vertex `⟨1⟩` of `N(Fin∗)`, our only colour. -/
abbrev Y1 : O _⦋0⦌ :=
  finStarVertex 1

/-- The fibre `C_⟨1⟩` of `p` over `⟨1⟩`. -/
abbrev F1 : SSet.{0} :=
  fiber p Y1

/-- The maximum of the entries of the tuple of `s`. -/
def tval (s : Tot) : ℕ :=
  Finset.univ.sup s.a

theorem tval_const_le (S : FinPointed) (i : ℕ) :
    tval ⟨S, fun _ => i⟩ ≤ i :=
  Finset.sup_le fun _ _ => le_refl i

theorem tval_const_one {S : FinPointed} (e : S = FinPointed.of 1) (i : ℕ) :
    tval ⟨S, fun _ => i⟩ = i := by
  subst e
  refine le_antisymm (tval_const_le _ i) ?_
  exact Finset.le_sup (f := fun _ : Fin 1 => i) (Finset.mem_univ 0)

theorem tot_eq_one (s : Tot) (e : s.X = FinPointed.of 1) :
    s = ⟨FinPointed.of 1, fun _ => tval s⟩ := by
  obtain ⟨S, w⟩ := s
  subst e
  congr 1
  funext k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact (le_antisymm (Finset.sup_le fun l _ => by rw [Subsingleton.elim l 0])
    (Finset.le_sup (f := w) (Finset.mem_univ 0))).symm

/-- The natural number recorded by a vertex of `C_⟨1⟩`. -/
def fval (v : F1 _⦋0⦌) : ℕ :=
  tval (((pullback.fst p (const (X := Δ[0]) Y1)).app _ v).obj 0)

theorem fib_X (v : F1 _⦋0⦌) :
    (((pullback.fst p (const (X := Δ[0]) Y1)).app _ v).obj 0).X = FinPointed.of 1 := by
  have over := pullback_cond_app p (const (X := Δ[0]) Y1) v
  rw [const_app_zero] at over
  exact congrArg (fun o : O _⦋0⦌ => o.down.obj 0) over

theorem fib_obj (v : F1 _⦋0⦌) :
    ((pullback.fst p (const (X := Δ[0]) Y1)).app _ v).obj 0 =
      ⟨FinPointed.of 1, fun _ => fval v⟩ :=
  tot_eq_one _ (fib_X v)

theorem tval_le_of_hom {s t : Tot} (φ : s ⟶ t) (e : s.X = t.X) (hφ : φ.1 = eqToHom e) :
    tval s ≤ tval t := by
  obtain ⟨S, w⟩ := s
  obtain ⟨T, w'⟩ := t
  change S = T at e
  subst e
  have entries := φ.2
  rw [hφ, eqToHom_refl, push_id] at entries
  exact Finset.sup_mono_fun fun k _ => entries k

/-- The fibre `C_⟨1⟩` is thin, with the order of `(ℕ, ≤)` as its relation. -/
def TF : Thin F1 where
  R v w := fval v ≤ fval w
  sep _ α β hv := by
    refine pullback.hom_ext (hom_ext_C ?_ fun v => ?_) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, Category.assoc]
      rw [pullback.condition]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [comp_app_apply, hv, comp_app_apply]
  rel ed := by
    let E := (pullback.fst p (const (X := Δ[0]) Y1)).app _ ed
    have over := pullback_cond_app p (const (X := Δ[0]) Y1) ed
    have hE : E ⋙ π = ((const (X := Δ[0]) Y1).app _
        ((pullback.snd p (const (X := Δ[0]) Y1)).app _ ed)).down := congrArg ULift.down over
    have arrow := CategoryTheory.Functor.congr_hom hE (homOfLE (Fin.zero_le (1 : Fin 2)))
    change fval (vtx ed 0) ≤ fval (vtx ed 1)
    rw [fval, fval, vtx_app, vtx_app]
    refine tval_le_of_hom (E.map (homOfLE (Fin.zero_le (1 : Fin 2))))
      ((Functor.congr_obj hE 0).trans (Functor.congr_obj hE 1).symm) ?_
    refine arrow.trans ?_
    first
      | exact eqToHom_trans _ _
      | exact (congrArg (fun r => eqToHom _ ≫ r) (Category.id_comp _)).trans
          (eqToHom_trans _ _)
  trans := le_trans
  lift {S} η hη := pullback.lift
    (liftLabel (stdSimplex.isTerminalObj₀.from S ≫ const Y1) (fun v => fval (η v)) hη)
    (stdSimplex.isTerminalObj₀.from S)
    (by rw [liftLabel_p])
  lift_app {S} η hη v := pullback_ext' (by
      rw [← comp_app_apply]
      rw [pullback.lift_fst]
      refine ComposableArrows.ext₀ ((tot_mk_congr ?_ ?_).trans (fib_obj (η v)).symm)
      · rw [comp_app_apply, const_app_zero]
        rfl
      · beta_reduce
        rw [vtx_zero])
    ((eq_pt _).trans (eq_pt _).symm)

theorem surj_of_inert {S T : FinPointed} (φ : S ⟶ T) (hφ : FinPointed.inert φ) :
    ∀ t : Fin T, ∃ s, φ.hom.toFun (some s) = some t := by
  intro t
  obtain ⟨s, hs, -⟩ := hφ t
  cases s with
  | some s => exact ⟨s, hs⟩
  | none => exact absurd (φ.hom.map_point.symm.trans hs) (by simp)

/-- The inclusion `f : Triv^⊗ ⟶ N(Fin∗)` as a vertex of the algebras; it sends `⟨1⟩` to `⟨1⟩`. -/
def toOperadV :
    (operadAlgebras trivOperad.{0}.ι (𝟙 O) : SSet.{0}) _⦋0⦌ :=
  ⟨vertexOfHom trivOperad.{0}.ι
      (Category.comp_id trivOperad.{0}.ι),
    mem_largestWith_zero fun ed hin => by
    rw [toHom_vertexOfHom]
    exact ⟨hin.1, isCocartesianEdge_id' _⟩⟩

theorem toHom_toOperadV :
    relativeFunctorSpace.toHom toOperadV.1 = trivOperad.{0}.ι :=
  toHom_vertexOfHom trivOperad.{0}.ι (Category.comp_id trivOperad.{0}.ι)

/-- Lifting a map `γ` to `N(Fin∗)` by tuples that are all constant with value `i` sends inert
edges to inert edges. -/
theorem isInertOver_liftLabel {S : SSet.{0}} (γ : S ⟶ O) (i : ℕ) (ed : S _⦋1⦌)
    (hed : IsInertOver (γ ≫ 𝟙 O) ed) :
    IsInertOver (p ≫ 𝟙 O) ((liftLabel γ (fun _ => i) fun _ => le_rfl).app _ ed) := by
  have below : (p ≫ 𝟙 O).app _ ((liftLabel γ (fun _ => i) fun _ => le_rfl).app _ ed) =
      (γ ≫ 𝟙 O).app _ ed := by
    rw [Category.comp_id, ← comp_app_apply, liftLabel_p, Category.comp_id]
  constructor
  · rw [below]
    exact hed.1
  · rw [Category.comp_id]
    refine isCocartesianEdge_of_eq _ (push_const_eq _ i (surj_of_inert _ ?_))
    exact hed.1

/-- The vertex of `C_⟨1⟩` with value `i`; the generator `C` is the case `i = 1`. -/
def gen (i : ℕ) : F1 _⦋0⦌ :=
  pullbackVertex (ComposableArrows.mk₀ (⟨FinPointed.of 1, fun _ => i⟩ : Tot) : C _⦋0⦌) pt
    (by
      rw [const_app_zero]
      exact congrArg ULift.up (ComposableArrows.ext₀ rfl))

theorem fval_gen (i : ℕ) : fval (gen i) = i := by
  unfold fval gen
  erw [pullbackVertex_fst]
  exact tval_const_one rfl i

/-- The `Triv`-algebra in `N(∫ F)` given by the colour `1`: it takes every object to a constant
tuple `(1, …, 1)`. -/
def algV :
    (operadAlgebrasOver (𝟙 O) (relativeFunctorSpace.toHom toOperadV.1) p :
      SSet.{0}) _⦋0⦌ :=
  ⟨vertexOfHom
      (liftLabel (relativeFunctorSpace.toHom toOperadV.1) (fun _ => 1)
        fun _ => le_rfl)
      (liftLabel_p _ _ _),
    mem_largestWith_zero fun ed hed => by
      rw [toHom_vertexOfHom]
      exact isInertOver_liftLabel _ 1 ed hed⟩

/-- The simplicial set `P(2)` over which the symmetric square is a colimit. -/
abbrev P2 : SSet.{0} :=
  (symmetricPowerIndex (𝟙 O) (relativeFunctorSpace.toHom toOperadV.1)
    Y1 2 : SSet.{0})

/-- The homotopy `h : Δ¹ × P(2) → N(Fin∗)` that `P(2)` carries by construction. -/
abbrev arr : Δ[1] ⊗ P2 ⟶ O :=
  symmetricPowerArrow (𝟙 O) _ Y1 2

theorem arr_end (i : Fin 2) :
    lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 P2) ≫ arr =
      Subcomplex.ι _ ≫ pullback.snd _ _ ≫
        pullback.fst _ _ ≫ evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm i) := by
  rw [arr, symmetricPowerArrow, uncurry_eq]
  rw [← Category.assoc, lift_whiskerLeft]
  unfold SSet.evalAt
  simp only [Category.assoc, Category.comp_id, Category.id_comp, comp_const, comp_lift_assoc]
  first
    | rfl
    | erw [Category.id_comp]

theorem arr_zero :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 P2) ≫ arr =
      (Subcomplex.ι _ ≫ pullback.fst _ _) ≫
        relativeFunctorSpace.toHom toOperadV.1 := by
  refine (arr_end 0).trans ?_
  rw [Category.assoc, pullback.condition]

theorem arr_one :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 P2) ≫
      arr = stdSimplex.isTerminalObj₀.from P2 ≫ const Y1 := by
  refine (arr_end 1).trans ?_
  erw [pullback.condition]
  simp only [← Category.assoc]
  congr 1
  refine stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The transport `h̄ : C ∘ q ⟶ h̄₁`, which lifts `h` by tuples with all entries `1`. -/
def transport : Δ[1] ⊗ P2 ⟶ C :=
  liftLabel arr (fun _ => 1) fun _ => le_rfl

/-- The far end `h̄₁ : P(2) ⟶ C_⟨1⟩` of the transport; it lands in the fibre. -/
def diagram : P2 ⟶ F1 :=
  pullback.lift
    (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 P2) ≫ transport)
    (stdSimplex.isTerminalObj₀.from P2)
    (by rw [transport, comp_liftLabel, liftLabel_p, arr_one])

theorem fval_diagram (v : P2 _⦋0⦌) : fval (diagram.app _ v) = 1 := by
  have colour := fib_X (diagram.app _ v)
  have total : (pullback.fst p (const (X := Δ[0]) Y1)).app _ (diagram.app _ v) =
      transport.app _ ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 P2)).app _ v) := by
    rw [← comp_app_apply, diagram]
    rw [pullback.lift_fst, comp_app_apply]
  rw [fval]
  rw [total] at colour ⊢
  exact tval_const_one colour 1

/-- The cocone with apex `1`, which shows that `Sym²(1) = 1`. -/
def symCocone :
    (coconeSpace diagram) _⦋0⦌ :=
  mkCocone diagram TF (gen 1) fun v => by
    change fval _ ≤ fval _
    rw [fval_gen, fval_diagram]

/-- The fold `⟨2⟩ → ⟨1⟩`, as a map `Δ¹ ⟶ N(Fin∗)`. -/
def foldMap : Δ[1] ⟶ O :=
  yonedaEquiv.symm (finStarEdge (FinPointed.fold 2))

/-- The fold `⟨2⟩ → ⟨1⟩`, as a vertex of `Fun(Δ¹, N(Fin∗))`. -/
def foldArrow : ((ihom Δ[1]).obj O) _⦋0⦌ :=
  (expIhom Δ[1] O).vert foldMap

theorem evalAt_foldArrow (i : Fin 2) :
    (evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm i)).app _ foldArrow =
      vtx (finStarEdge (FinPointed.fold 2)) i := by
  rw [evalAt, lift_const_ev_app]
  rw [foldArrow, ExpData.ev_vert, foldMap]
  rfl

theorem vtx_fold_zero :
    vtx (finStarEdge.{0} (FinPointed.fold 2)) 0 = finStarVertex 2 :=
  congrArg ULift.up <| ComposableArrows.ext₀ rfl

theorem vtx_fold_one :
    vtx (finStarEdge.{0} (FinPointed.fold 2)) 1 = finStarVertex 1 :=
  congrArg ULift.up <| ComposableArrows.ext₀ rfl

/-- The fold `⟨2⟩ → ⟨1⟩`, as a vertex of the slice `O^⊗_{/⟨1⟩}`. -/
def sliceV :
    (pullback (evalAt (K := Δ[1]) O (stdSimplex.obj₀Equiv.symm 1))
      (const (X := Δ[0]) Y1)) _⦋0⦌ :=
  pullbackVertex foldArrow pt (by
    rw [evalAt_foldArrow, vtx_fold_one, const_app_zero])

/-- The vertex `⟨2⟩` of `Triv^⊗`. -/
def trivTwo :
    (trivOperad.{0} : SSet.{0}) _⦋0⦌ :=
  ⟨finStarVertex 2, mem_largestWith fun _ =>
    ⟨fun j => ⟨some j, rfl, fun _ e => e⟩, isCocartesianEdge_id' _⟩⟩

theorem edgeOfArrowVertex_foldArrow :
    edgeOfArrowVertex foldArrow =
      finStarEdge.{0} (FinPointed.fold 2) := by
  unfold edgeOfArrowVertex
  unfold foldArrow ExpData.vert
  rw [Equiv.symm_apply_apply]
  change yonedaEquiv (lift (𝟙 Δ[1]) _ ≫
    uncurry (curry (fst Δ[1] Δ[0] ≫ foldMap))) = _
  rw [uncurry_curry, lift_fst_assoc, Category.id_comp]
  rw [foldMap, Equiv.apply_symm_apply]

/-- The vertex of `P(2)` that consists of `⟨2⟩` and the fold `⟨2⟩ → ⟨1⟩`. -/
def foldVertex : P2 _⦋0⦌ :=
  ⟨pullbackVertex trivTwo sliceV (by
      rw [toHom_toOperadV, overSliceSource, comp_app_apply]
      rw [sliceV, pullbackVertex_fst, evalAt_foldArrow, vtx_fold_zero]
      rfl), fun g => by
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [FunctorToTypes.map_id_apply, op_id]
    refine ⟨?_, ?_⟩
    · rw [pullbackVertex_fst]
      rfl
    · rw [pullbackVertex_snd, sliceV]
      rw [pullbackVertex_fst, edgeOfArrowVertex_foldArrow]
      intro t ht
      cases t with
      | none => rfl
      | some t =>
        first
          | exact absurd ht (by intro h; cases h)
          | exact absurd ht (by simp [FinPointed.fold, FinPointed.ofPartial, Option.bind])⟩

theorem isColimit_symCocone :
    IsColimitCocone symCocone :=
  isColimitCocone_of_thin diagram TF _ fun w => by
    have bound := rel_coconeApex TF w foldVertex
    change fval _ ≤ fval _ at bound
    rw [fval_diagram] at bound
    change fval _ ≤ fval _
    rw [symCocone, coconeApex_mkCocone]
    rw [fval_gen]
    exact bound

theorem toHom_toOperadV_app (t : (trivOperad.{0} : SSet.{0}) _⦋0⦌) :
    (relativeFunctorSpace.toHom toOperadV.1).app _ t =
      trivOperad.{0}.ι.app _ t := by
  rw [toHom_toOperadV]

theorem toHom_algV :
    relativeFunctorSpace.toHom algV.1 =
      liftLabel (relativeFunctorSpace.toHom toOperadV.1) (fun _ => 1)
        (fun _ => le_rfl) :=
  toHom_vertexOfHom _ <| liftLabel_p _ _ _

theorem const_eq_yoneda (w : P2 _⦋0⦌) :
    stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.yonedaEquiv.symm w = const w := by
  have point : SSet.yonedaEquiv.symm w = (const w : Δ[0] ⟶ P2) := by
    rw [Equiv.symm_apply_eq]
    exact (const_app_zero w (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌)).symm
  rw [point, comp_const]

theorem arr_edge (w : P2 _⦋0⦌) :
    arr.app _ (yonedaEquiv (lift (𝟙 Δ[1]) (const w))) =
      edgeOfArrowVertex
        ((Subcomplex.ι _ ≫ pullback.snd _ _ ≫ pullback.fst _ _).app _ w) := by
  have nat : SSet.yonedaEquiv.symm
      ((Subcomplex.ι _ ≫ pullback.snd _ _ ≫ pullback.fst _ _).app _ w) =
      SSet.yonedaEquiv.symm w ≫ (Subcomplex.ι _ ≫ pullback.snd _ _ ≫ pullback.fst _ _) := by
    rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [← yonedaEquiv_comp]
  rw [edgeOfArrowVertex]
  congr 1
  rw [nat, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, const_eq_yoneda]
  first
    | rfl
    | erw [Category.id_comp]

theorem arr_vtx (w : P2 _⦋0⦌) (i : Fin 2) :
    vtx (yonedaEquiv (lift (𝟙 Δ[1]) (const w))) i =
      (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 P2)).app _ w := by
  rw [vtx_yonedaEquiv]
  exact Prod.ext (const_app_zero (stdSimplex.obj₀Equiv.symm i) w).symm
    (const_app_zero w (stdSimplex.obj₀Equiv.symm i))

theorem arr_obj (w : P2 _⦋0⦌) (i : Fin 2) :
    (arr.app _ (yonedaEquiv (lift (𝟙 Δ[1]) (const w)))).down.obj i =
      ((lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 P2) ≫ arr).app _ w).down.obj 0 := by
  rw [comp_app_apply]
  rw [← arr_vtx, vtx_app]
  rfl

/-- The morphism of `Fin∗` that `h` gives at the vertex `w`. -/
abbrev arrE (w : P2 _⦋0⦌) : ComposableArrows FinPointed 1 :=
  (arr.app _ (yonedaEquiv (lift (𝟙 Δ[1]) (const w)))).down

theorem surj_arr (w : P2 _⦋0⦌) (t : Fin ((arrE w).obj 1)) :
    ∃ s : Fin ((arrE w).obj 0), (arrE w).hom.hom.toFun (some s) = some t := by
  have member := w.2 (𝟙 _)
  simp only [op_id, Functor.map_id_apply] at member
  -- only the base point goes to the base point, as the arrow is active
  have active : FinPointed.IsActive (arrE w).hom := by
    rw [arrE, arr_edge]
    exact member.2
  -- the arrow goes from `⟨2⟩` to `⟨1⟩`
  have source : (arrE w).obj 0 = FinPointed.of 2 := by
    rw [arrE, arr_obj, arr_zero]
    rw [comp_app_apply, toHom_toOperadV_app]
    exact congrArg (fun o : O _⦋0⦌ => o.down.obj 0) member.1
  have target : (arrE w).obj 1 = FinPointed.of 1 := by
    rw [arrE, arr_obj, arr_one]
    rw [comp_app_apply, const_app_zero]
    rfl
  have single : Subsingleton (Fin ((arrE w).obj 1)) := by
    rw [target]
    infer_instance
  let s : Fin ((arrE w).obj 0) := ⟨0, by rw [source]; exact Nat.two_pos⟩
  cases hs : (arrE w).hom.hom.toFun (some s) with
  | none => exact absurd (active _ hs) (by simp)
  | some t' => exact ⟨s, hs.trans (congrArg some (@Subsingleton.elim _ single t' t))⟩

/-- The symmetric square `Sym²_{Comm,⟨1⟩}(1)` in the poset `(ℕ, ≤)`, whose cocartesian symmetric
monoidal structure is `(max, 0)`. -/
def symmetricPowerModel :
    SymmetricPower (𝟙 O) p Y1 Y1 (gen 1) 2 where
  toOperad := toOperadV
  toOperad_one x hx := by
    rw [toHom_toOperadV]
    exact hx
  alg := algV
  alg_one x hx := by
    have colour : (relativeFunctorSpace.toHom toOperadV.1).app _ x = finStarVertex 1 := by
      rw [toHom_toOperadV]
      exact hx
    rw [toHom_algV]
    unfold gen
    erw [pullbackVertex_fst]
    exact ComposableArrows.ext₀
      (tot_mk_congr (congrArg (fun o : O _⦋0⦌ => o.down.obj 0) colour) rfl)
  transport := transport
  transport_over := liftLabel_p arr _ _
  transport_zero := by
    rw [transport, comp_liftLabel]
    rw [toHom_algV, comp_liftLabel]
    exact liftLabel_congr arr_zero _ _
  transport_cocartesian v := by
    rw [yonedaEquiv_comp]
    exact isCocartesianEdge_of_eq _ (push_const_eq _ 1 (surj_arr v))
  diagram := diagram
  diagram_eq := pullback.lift_fst _ _ _ |>.symm
  cocone := symCocone
  isColimit := isColimit_symCocone

/-- The homotopy of a cocone `w` on vertices: take the leg at `v` and evaluate it at the end `e`.
The value is `r v` when `e = 0` and the apex when `e = 1`. -/
theorem coconeHomotopy_app {K Z : SSet.{0}} {r : K ⟶ Z} (w : (coconeSpace r) _⦋0⦌)
    (e : (Δ[1] : SSet.{0}) _⦋0⦌) (v : K _⦋0⦌) :
    (coconeHomotopy w).app _ (pair e v) =
      (expSHom Δ[1] Z).ev e ((expIhom K _).ev v (coconeLegs w)) := by
  have leg := (expIhom K (sHom Δ[1] Z)).Φ_app (SSet.yonedaEquiv.symm (coconeLegs w)) v
    ((stdSimplex.isTerminalObj₀.from K).app _ v)
  rw [yonedaEquiv_symm_app_zero] at leg
  rw [coconeHomotopy, comp_app_apply, whiskerLeft_app_pair]
  rw [← expIhom_ev, comp_app_apply]
  exact congrArg ((expIhom Δ[1] Z).ev e) leg

theorem obj₀Equiv_δ {n : ℕ} (i : Fin (n + 2)) (x : (Δ[n] : SSet.{0}) _⦋0⦌) :
    stdSimplex.obj₀Equiv ((stdSimplex.δ i).app _ x) =
      i.succAbove (stdSimplex.obj₀Equiv x) :=
  rfl

theorem obj₀Equiv_σ {n : ℕ} (i : Fin (n + 1)) (x : (Δ[n + 1] : SSet.{0}) _⦋0⦌) :
    stdSimplex.obj₀Equiv ((stdSimplex.σ i).app _ x) =
      i.predAbove (stdSimplex.obj₀Equiv x) :=
  rfl

/-- Label a vertex of `Δ[d] ⊗ K` by the value of `c` at its first coordinate. -/
def slab {d : ℕ} {K : SSet.{0}} (c : Fin (d + 1) → ℕ)
    (x : (Δ[d] ⊗ K : SSet.{0}) _⦋0⦌) : ℕ :=
  c (stdSimplex.obj₀Equiv x.1)

theorem slab_mono {d : ℕ} {K : SSet.{0}} {c : Fin (d + 1) → ℕ} (hc : Monotone c)
    (ed : (Δ[d] ⊗ K : SSet.{0}) _⦋1⦌) : slab c (vtx ed 0) ≤ slab c (vtx ed 1) :=
  hc (stdSimplex.monotone_apply ed.1 (Fin.zero_le 1))

/-- The labels `(1, 3)` on `Δ[1]`, which stand for the arrow `φ : 1 ≤ 3`. -/
def l01 : Fin 2 → ℕ :=
  ![1, 3]

/-- The labels `(1, 1, 3)` on `Δ[2]`, for `h̄` followed by `g`. -/
def lCell : Fin 3 → ℕ :=
  ![1, 1, 3]

/-- The labels `(1, 3, 3)` on `Δ[2]`, for `φ ∘ q` followed by `A ∘ h`. -/
def lUnit : Fin 3 → ℕ :=
  ![1, 3, 3]

theorem l01_mono : Monotone l01 :=
  Fin.monotone_iff_le_succ.mpr (by decide)

theorem lCell_mono : Monotone lCell :=
  Fin.monotone_iff_le_succ.mpr (by decide)

theorem lUnit_mono : Monotone lUnit :=
  Fin.monotone_iff_le_succ.mpr (by decide)

theorem lift_const_liftLabel {K : SSet.{0}} {d : ℕ} (i : Fin (d + 1)) (γ : Δ[d] ⊗ K ⟶ O)
    {c : Fin (d + 1) → ℕ} (hc : Monotone c) :
    lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ liftLabel γ (slab c) (slab_mono hc) =
      liftLabel (lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ γ) (fun _ => c i)
        (fun _ => le_rfl) := by
  rw [comp_liftLabel]
  refine liftLabel_congr' _ (funext fun v => ?_) _ _
  change c (stdSimplex.obj₀Equiv
    ((const (stdSimplex.obj₀Equiv.symm i) : K ⟶ Δ[d]).app _ v)) = c i
  rw [const_app_zero, stdSimplex.obj₀Equiv.apply_symm_apply]

theorem whiskerRight_liftLabel {K : SSet.{0}} {d d' : ℕ} (φ : Δ[d'] ⟶ Δ[d])
    (γ : Δ[d] ⊗ K ⟶ O) {c : Fin (d + 1) → ℕ} (hc : Monotone c)
    (c' : (Δ[d'] ⊗ K : SSet.{0}) _⦋0⦌ → ℕ)
    (hc' : ∀ ed : (Δ[d'] ⊗ K : SSet.{0}) _⦋1⦌, c' (vtx ed 0) ≤ c' (vtx ed 1))
    (e : ∀ x : (Δ[d'] ⊗ K : SSet.{0}) _⦋0⦌, c (stdSimplex.obj₀Equiv (φ.app _ x.1)) = c' x) :
    φ ▷ K ≫ liftLabel γ (slab c) (slab_mono hc) = liftLabel (φ ▷ K ≫ γ) c' hc' := by
  rw [comp_liftLabel]
  refine liftLabel_congr' _ (funext e) _ _

theorem δ2σ1 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := by
  exact CosimplicialObject.δ_comp_σ_succ (i := 1) (X := SSet.stdSimplex)

theorem δ0σ1 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫
        (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  exact CosimplicialObject.δ_comp_σ_of_le (i := 0) (j := 0) (X := SSet.stdSimplex) le_rfl

theorem δ2σ0 :
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫
        (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) := by
  exact CosimplicialObject.δ_comp_σ_of_gt (i := 1) (j := 0) (X := SSet.stdSimplex) (by decide)

theorem δ1σ1 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := by
  exact CosimplicialObject.δ_comp_σ_self (i := 1) (X := SSet.stdSimplex)

theorem δ1σ0 :
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := by
  exact CosimplicialObject.δ_comp_σ_succ (i := 0) (X := SSet.stdSimplex)

theorem δ0σ0 :
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{0}) := by
  exact CosimplicialObject.δ_comp_σ_self (i := 0) (X := SSet.stdSimplex)

theorem yonedaEquiv_δ0 :
    SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 1 := by
  refine stdSimplex.obj₀Equiv.injective ?_
  rw [Equiv.apply_symm_apply]
  rfl

theorem yonedaEquiv_δ1 :
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1]) =
      stdSimplex.obj₀Equiv.symm 0 := by
  refine stdSimplex.obj₀Equiv.injective ?_
  rw [Equiv.apply_symm_apply]
  rfl

theorem yonedaEquiv_symm_eq_const {S : SSet.{0}} (x : S _⦋0⦌) :
    SSet.yonedaEquiv.symm x = const x := by
  rw [Equiv.symm_apply_eq]
  exact (const_app_zero x (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{0}) _⦋0⦌)).symm

theorem const_of_pt {Z : SSet.{0}} (g : Δ[0] ⟶ Z) : g = const (SSet.yonedaEquiv g) :=
  (SSet.yonedaEquiv.symm_apply_apply g).symm.trans (yonedaEquiv_symm_eq_const _)

theorem whisker_const_arr (a : Δ[1] ⟶ Δ[0]) (b : Δ[0] ⟶ Δ[1])
    (i : Fin 2) (hb : SSet.yonedaEquiv b = stdSimplex.obj₀Equiv.symm i) :
    (a ≫ b) ▷ P2 ≫ arr =
      snd _ _ ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 P2) ≫ arr := by
  have whisker : (a ≫ b) ▷ P2 =
      snd Δ[1] P2 ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 P2) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [const_of_pt b, hb, whiskerRight_fst, comp_const, comp_const, Category.assoc,
        lift_fst, comp_const]
    · simp only [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  rw [whisker, Category.assoc]

theorem whisker_arr_of_eq {d d' : ℕ} {a : Δ[d] ⟶ Δ[d']} {b : Δ[d'] ⟶ Δ[1]}
    {c : Δ[d] ⟶ Δ[1]} (hc : a ≫ b = c) :
    a ▷ P2 ≫ b ▷ P2 ≫ arr = c ▷ P2 ≫ arr := by
  subst hc
  exact (comp_whiskerRight_assoc a b P2 arr).symm

theorem hom_ext_C_one {S : SSet.{0}} {α β : S ⟶ C} (hover : α ≫ p = β ≫ p)
    (colour : ∀ v : S _⦋0⦌, ((β.app _ v).obj 0).X = FinPointed.of 1)
    (labels : ∀ v : S _⦋0⦌, ((α.app _ v).obj 0).X = FinPointed.of 1 →
      tval ((α.app _ v).obj 0) = tval ((β.app _ v).obj 0)) :
    α = β := by
  refine hom_ext_C hover fun v => ?_
  have below : (α ≫ p).app (op ⦋0⦌) v = (β ≫ p).app (op ⦋0⦌) v := by rw [hover]
  have colour' : ((α.app _ v).obj 0).X = FinPointed.of 1 :=
    (congrArg (fun o : O _⦋0⦌ => o.down.obj 0) below).trans (colour v)
  have normal := tot_eq_one _ colour'
  rw [labels v colour'] at normal
  exact ComposableArrows.ext₀ (normal.trans (tot_eq_one _ (colour v)).symm)

theorem tval_liftLabel {K : SSet.{0}} {γ : K ⟶ O} {c : K _⦋0⦌ → ℕ}
    {hlab : ∀ ed : K _⦋1⦌, c (vtx ed 0) ≤ c (vtx ed 1)} (v : K _⦋0⦌)
    (hv : (((liftLabel γ c hlab).app _ v).obj 0).X = FinPointed.of 1) :
    tval (((liftLabel γ c hlab).app _ v).obj 0) = c v :=
  Eq.trans (tval_const_one hv _) (congrArg c (vtx_zero v 0))

/-- The object `3`, viewed as a commutative algebra `A`: over `N(Fin∗)` it is the section whose
values are the tuples with all entries equal to `3`. -/
def algThree :
    (operadAlgebrasOver (𝟙 O) (𝟙 O) p : SSet.{0}) _⦋0⦌ :=
  ⟨vertexOfHom
      (liftLabel (𝟙 O) (fun _ => 3) fun _ => le_rfl)
      (liftLabel_p _ _ _),
    mem_largestWith_zero fun ed hed => by
      rw [toHom_vertexOfHom]
      exact isInertOver_liftLabel _ 3 ed hed⟩

theorem toHom_algThree :
    relativeFunctorSpace.toHom algThree.1 = liftLabel (𝟙 O) (fun _ => 3) fun _ => le_rfl := by
  exact toHom_vertexOfHom _ (liftLabel_p _ _ _)

/-- The map of `Triv`-algebras `φ : C → A ∘ f`, given entrywise by `1 ≤ 3`. -/
def unitMap :
    Δ[1] ⊗ (trivOperad.{0} : SSet.{0}) ⟶ C :=
  liftLabel (snd _ _ ≫ relativeFunctorSpace.toHom toOperadV.1)
    (slab l01) (slab_mono l01_mono)

/-- The cocone `g` under `h̄₁` whose apex is `A(⟨1⟩) = 3`. -/
def gCocone :
    (coconeSpace diagram) _⦋0⦌ :=
  mkCocone diagram TF (gen 3) fun v => by
    change fval _ ≤ fval _
    rw [fval_diagram, fval_gen]
    decide

/-- The 2-cell made of `h̄` followed by `g`; it lies over `h ∘ σ₁` and has labels `(1, 1, 3)`. -/
def cellMap : Δ[2] ⊗ P2 ⟶ C :=
  liftLabel (stdSimplex.σ 1 ▷ P2 ≫ arr)
    (slab lCell) (slab_mono lCell_mono)

/-- The 2-cell made of `φ ∘ q` followed by `A ∘ h`; it lies over `h ∘ σ₀` and has labels
`(1, 3, 3)`. -/
def unitCellMap : Δ[2] ⊗ P2 ⟶ C :=
  liftLabel (stdSimplex.σ 0 ▷ P2 ≫ arr)
    (slab lUnit) (slab_mono lUnit_mono)

theorem apex_le :
    TF.R (coconeApex symCocone) (coconeApex gCocone) := by
  have source : fval (coconeApex symCocone) = 1 := by
    unfold symCocone
    rw [coconeApex_mkCocone, fval_gen]
  have target : fval (coconeApex gCocone) = 3 := by
    unfold gCocone
    rw [coconeApex_mkCocone, fval_gen]
  change fval _ ≤ fval _
  rw [source, target]
  decide

/-- The comparison of cocones which on apexes is the edge from `Sym²(1) = 1` to `3`. -/
def comparisonData :
    ColimitComparison diagram gCocone where
  colim := symCocone
  isColimit := isColimit_symCocone
  edge :=
    coconeEdge TF symCocone gCocone apex_le
  src :=
    coconeEdge_src TF _ _ apex_le
  tgt :=
    coconeEdge_tgt TF _ _ apex_le

theorem sHom_ev_fval (w : (coconeSpace diagram) _⦋0⦌) (e : Fin 2) (v : P2 _⦋0⦌) :
    fval ((expSHom Δ[1] F1).ev (stdSimplex.obj₀Equiv.symm e)
      ((expIhom P2 _).ev v (coconeLegs w))) =
      if e = 0 then 1 else fval (coconeApex w) := by
  have ends : e = 0 ∨ e = 1 := by fin_cases e <;> simp
  obtain rfl | rfl := ends
  · rw [(cocone_leg diagram w v).1, fval_diagram]
    rfl
  · rw [(cocone_leg diagram w v).2]
    rfl

theorem cell_zero_eq :
    stdSimplex.δ 0 ▷ P2 ≫ cellMap = coconeHomotopy gCocone ≫ pullback.fst _ _ := by
  refine hom_ext_C_one ?_ (fun _ => fib_X _) (fun y hy => ?_)
  · -- both sides lie over the constant map at `⟨1⟩`
    rw [Category.assoc, Category.assoc, pullback.condition, cellMap, liftLabel_p]
    refine (whisker_arr_of_eq δ0σ1).trans ?_
    refine (whisker_const_arr _ _ 1 yonedaEquiv_δ0).trans ?_
    rw [arr_one]
    simp only [comp_const]
  · -- the labels agree at each vertex
    obtain ⟨s, v⟩ := y
    obtain ⟨e, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
    refine (tval_liftLabel (K := Δ[2] ⊗ P2) (hlab := slab_mono lCell_mono) _ hy).trans ?_
    refine Eq.trans ?_ ((congrArg fval (coconeHomotopy_app gCocone _ v)).trans
      (sHom_ev_fval gCocone e v)).symm
    rw [gCocone, coconeApex_mkCocone,
      fval_gen]
    change lCell ((0 : Fin 3).succAbove (stdSimplex.obj₀Equiv.{0}
      (stdSimplex.obj₀Equiv.{0}.symm e))) = _
    rw [Equiv.apply_symm_apply]
    fin_cases e <;> rfl

/-- The comparison from `Sym²(1) = 1` to `A(⟨1⟩) = 3`, with all its coherence data. -/
def comparisonModel :
    symmetricPowerModel.Comparison algThree where
  unit := unitMap
  unit_zero := by
    change _ = relativeFunctorSpace.toHom algV.1
    rw [toHom_algV, unitMap, lift_const_liftLabel 0 _ l01_mono]
    refine liftLabel_congr ?_ _ _
    rw [lift_snd_assoc, Category.id_comp]
  unit_one := by
    change _ = relativeFunctorSpace.toHom toOperadV.1 ≫ relativeFunctorSpace.toHom algThree.1
    rw [toHom_algThree, comp_liftLabel, unitMap, lift_const_liftLabel 1 _ l01_mono]
    refine liftLabel_congr ?_ _ _
    rw [lift_snd_assoc, Category.id_comp, Category.comp_id]
  unit_over := liftLabel_p _ _ _
  cocone := gCocone
  cocone_apex := by
    refine (congrArg (fun a => (pullback.fst p (const (X := Δ[0]) Y1)).app _ a) <|
      coconeApex_mkCocone diagram TF (gen 3) _).trans ?_
    rw [toHom_algThree]
    unfold gen
    erw [pullbackVertex_fst]
    exact ComposableArrows.ext₀ rfl
  cell := cellMap
  cell_two := by
    refine (whiskerRight_liftLabel (K := P2) (stdSimplex.δ 2) _ lCell_mono
      (fun _ => 1) (fun _ => le_rfl) (fun v => by
        change lCell ((2 : Fin 3).succAbove (stdSimplex.obj₀Equiv v.1)) = 1
        generalize stdSimplex.obj₀Equiv v.1 = e
        fin_cases e <;> rfl)).trans ?_
    exact liftLabel_congr
      ((whisker_arr_of_eq δ2σ1).trans (by rw [id_whiskerRight, Category.id_comp])) _ _
  cell_zero := cell_zero_eq
  cell_over := liftLabel_p _ _ _
  unitCell := unitCellMap
  unitCell_two := by
    refine (whiskerRight_liftLabel (K := P2) (stdSimplex.δ 2) _ lUnit_mono
      (slab l01) (slab_mono l01_mono) (fun v => by
        change lUnit ((2 : Fin 3).succAbove (stdSimplex.obj₀Equiv v.1)) = l01 _
        generalize stdSimplex.obj₀Equiv v.1 = e
        fin_cases e <;> rfl)).trans ?_
    refine Eq.trans ?_ <| (comp_liftLabel _ _ _ _).symm
    refine liftLabel_congr ?_ _ _
    refine (whisker_arr_of_eq δ2σ0).trans ?_
    refine (whisker_const_arr _ _ 0 yonedaEquiv_δ1).trans ?_
    rw [arr_zero, Category.assoc]
    refine (whiskerLeft_snd_assoc _ _ _).symm
  unitCell_zero := by
    refine (whiskerRight_liftLabel (K := P2) (stdSimplex.δ 0) _ lUnit_mono
      (fun _ => 3) (fun _ => le_rfl) (fun v => by
        change lUnit ((0 : Fin 3).succAbove (stdSimplex.obj₀Equiv v.1)) = 3
        generalize stdSimplex.obj₀Equiv v.1 = e
        fin_cases e <;> rfl)).trans ?_
    change _ = arr ≫ relativeFunctorSpace.toHom algThree.1
    rw [toHom_algThree]
    rw [comp_liftLabel]
    refine liftLabel_congr ?_ _ _
    exact (whisker_arr_of_eq δ0σ0).trans
      (by rw [id_whiskerRight, Category.id_comp, Category.comp_id])
  unitCell_over := liftLabel_p _ _ _
  cell_one := by
    refine (whiskerRight_liftLabel (K := P2) (stdSimplex.δ 1) _ lCell_mono
      (slab l01) (slab_mono l01_mono) (fun v => by
        change lCell ((1 : Fin 3).succAbove (stdSimplex.obj₀Equiv v.1)) = l01 _
        generalize stdSimplex.obj₀Equiv v.1 = e
        fin_cases e <;> rfl)).trans ?_
    refine Eq.trans ?_ (whiskerRight_liftLabel (K := P2) (stdSimplex.δ 1) _ lUnit_mono
      (slab l01) (slab_mono l01_mono) (fun v => by
        change lUnit ((1 : Fin 3).succAbove (stdSimplex.obj₀Equiv v.1)) = l01 _
        generalize stdSimplex.obj₀Equiv v.1 = e
        fin_cases e <;> rfl)).symm
    refine liftLabel_congr ?_ _ _
    have unwhisker : 𝟙 Δ[1] ▷ P2 ≫ arr = arr := by rw [id_whiskerRight, Category.id_comp]
    exact ((whisker_arr_of_eq δ1σ1).trans unwhisker).trans
      ((whisker_arr_of_eq δ1σ0).trans unwhisker).symm
  comparison := comparisonData
  comparison_colim := rfl

end Model

/-- An instance of HA Construction 3.1.3.9 with `O^⊗ = N(Fin∗)`, `X = Y = ⟨1⟩` and `n = 2`: the
symmetric square `Sym²_{Comm,⟨1⟩}(1)` of the generator `C = 1 ∈ C_⟨1⟩` in the cocartesian symmetric
monoidal poset `C^⊗ = (ℕ, ≤, max, 0)^⊔ ⟶ N(Fin∗)`. The ingredients are:
* the inclusion `f : Triv^⊗ ⟶ N(Fin∗)` and the `Triv`-algebra of constant tuples `(1, …, 1)`;
* the space `P(2)` of active maps `⟨2⟩ → ⟨1⟩`, which is nonempty since it contains the fold map;
* over each such map, the coCartesian transport `(1, 1) ⟶ 1 = 1 ⊔ 1`;
* the colimit cocone of the diagram `h̄₁ ≡ 1`, whose apex is `Sym²(1) = 1`. -/
def symmetricPowerTwo :
    SymmetricPower (𝟙 Model.O) Model.p Model.Y1 Model.Y1 (Model.gen 1) 2 :=
  Model.symmetricPowerModel

/-- The object underlying `symmetricPowerTwo` is the element `1` of `C_⟨1⟩ = (ℕ, ≤)`. -/
theorem fval_symmetricPowerTwo_obj :
    Model.fval symmetricPowerTwo.obj = 1 := by
  have apex : Model.fval (coconeApex Model.symCocone) = 1 := by
    unfold Model.symCocone
    rw [ThinSSet.coconeApex_mkCocone, Model.fval_gen]
  exact apex

/-- An instance of the comparison map `Sym²_{Comm,⟨1⟩}(1) → A(⟨1⟩)` of HA Remark 3.1.3.11, for
`symmetricPowerTwo` and the commutative algebra `A = 3` in `(ℕ, ≤, max, 0)^⊔`. Here `A` consists of
the constant tuples `(3, …, 3)`; in a cocartesian symmetric monoidal category every object is a
commutative algebra (HA Proposition 2.4.3.9). The map of `Triv`-algebras is
`φ : C = 1 ≤ 3 = A(⟨1⟩)`, and the remaining data are:
* the cocone `g : h̄₁ → 3`;
* two 2-cells with the same composite `1 → 3` over `h`, namely `h̄` then `g` (labels `1, 1, 3`) and
  `φ ∘ q` then `A ∘ h` (labels `1, 3, 3`);
* the edge of cocones from the colimit cocone, with apex `1`, to `g`, with apex `3`, which is the
  map `Sym²(1) = 1 ≤ 3`. -/
def comparisonTwo :
    symmetricPowerTwo.Comparison Model.algThree :=
  Model.comparisonModel

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.FreeAlgebra

