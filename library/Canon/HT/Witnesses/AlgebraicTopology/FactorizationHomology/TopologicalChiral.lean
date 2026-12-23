import Canon.AlgebraicTopology.FactorizationHomology.TopologicalChiral

universe u

open CategoryTheory MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite SimplicialCategory SSet

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.FactorizationHomology.TopologicalChiral

namespace NerveLift

section Arrows
variable {C : Type} [Category.{0} C]

theorem arrow_conj {a b a' b' : C} (u : a ⟶ b) (ha : a' = a) (hb : b = b') :
    Arrow.mk (eqToHom ha ≫ u ≫ eqToHom hb) = Arrow.mk u := by
  subst ha hb
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl]

theorem arrow_comp {a b c a' b' c' : C} (p : a ⟶ b) (q : b ⟶ c)
    (p' : a' ⟶ b') (q' : b' ⟶ c')
    (hp : Arrow.mk p = Arrow.mk p') (hq : Arrow.mk q = Arrow.mk q') :
    Arrow.mk (p ≫ q) = Arrow.mk (p' ≫ q') := by
  obtain ⟨rfl, rfl, ep⟩ := (Arrow.mk_eq_mk_iff _ _).1 hp
  obtain ⟨_, rfl, eq'⟩ := (Arrow.mk_eq_mk_iff _ _).1 hq
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl] at ep eq'
  subst ep eq'
  rfl

theorem arrow_map {B : Type} [Category.{0} B] (F : C ⥤ B) {a b a' b' : C}
    {p : a ⟶ b} {p' : a' ⟶ b'} (hp : Arrow.mk p = Arrow.mk p') :
    Arrow.mk (F.map p) = Arrow.mk (F.map p') := by
  obtain ⟨rfl, rfl, ep⟩ := (Arrow.mk_eq_mk_iff _ _).1 hp
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl] at ep
  subst ep
  rfl

theorem arrow_eq {a b : C} {p q : a ⟶ b} (hpq : Arrow.mk p = Arrow.mk q) : p = q :=
  (Arrow.mk_inj _ _).1 hpq

end Arrows

/-- A morphism `u : a ⟶ b` is strongly `F`-coCartesian, in the 1-categorical sense, when each way of
factoring `F.map v` through `F.map u` comes from exactly one way of factoring `v` through `u`. -/
def IsStrongCocart {C B : Type} [Category.{0} C] [Category.{0} B] (F : C ⥤ B)
    {a b : C} (u : a ⟶ b) : Prop :=
  ∀ {c : C} (v : a ⟶ c) (w : F.obj b ⟶ F.obj c),
    F.map u ≫ w = F.map v → ∃! k : b ⟶ c, u ≫ k = v ∧ F.map k = w

theorem IsStrongCocart.of_arrow {C B : Type} [Category.{0} C] [Category.{0} B]
    {F : C ⥤ B} {a b a' b' : C} {u : a ⟶ b} {u' : a' ⟶ b'}
    (hu : IsStrongCocart F u) (same : Arrow.mk u' = Arrow.mk u) :
    IsStrongCocart F u' := by
  obtain ⟨rfl, rfl, eu⟩ := (Arrow.mk_eq_mk_iff _ _).1 same
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl] at eu
  subst eu
  assumption

section Horn
variable {C : Type} [Category.{0} C] {n : ℕ}

/-- The simplex of the horn `Λ[n+2, 0]` given by a map `u` into `⦋n+2⦌` whose image misses a
nonzero vertex. -/
def hs {m : ℕ} (u : ⦋m⦌ ⟶ ⦋n + 2⦌)
    (hu : ∃ v, v ≠ 0 ∧ ∀ i, u.toOrderHom i ≠ v) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌ :=
  ⟨stdSimplex.objMk u.toOrderHom, by
    obtain ⟨v, v0, miss⟩ := hu
    rw [mem_horn_iff_notMem_range]
    exact ⟨v, v0, by rintro ⟨i, e⟩; exact miss i e⟩⟩

variable (s : (Λ[n + 2, 0] : SSet.{0}) ⟶ nerve C)

/-- The arrow of `C` that `s` attaches to the pair `i ≤ j` of vertices of a simplex `x` of the
horn. -/
def ar {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (i j : Fin (m + 1))
    (hij : i ≤ j) : Arrow C :=
  Arrow.mk ((s.app _ x).map (homOfLE hij))

theorem ar_map {m m' : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (u : ⦋m'⦌ ⟶ ⦋m⦌)
    (i j : Fin (m' + 1)) (hij : i ≤ j) :
    ar s ((Λ[n + 2, 0] : SSet.{0}).map u.op x) i j hij =
      ar s x (u.toOrderHom i) (u.toOrderHom j) (u.toOrderHom.monotone hij) := by
  unfold ar
  rw [NatTrans.naturality_apply]
  rfl

theorem ar_eq_of {m m' : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (y : (Λ[n + 2, 0] : SSet.{0}) _⦋m'⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j) (k l : Fin (m' + 1)) (hkl : k ≤ l)
    (e : x.1 i = y.1 k) (e' : x.1 j = y.1 l) :
    ar s x i j hij = ar s y k l hkl := by
  -- the two pairs span the same edge of the horn
  have edges : (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe i j hij).op x =
      (Λ[n + 2, 0] : SSet.{0}).map (SimplexCategory.mkOfLe k l hkl).op y := by
    refine Subtype.ext (DFunLike.ext _ _ fun w => ?_)
    fin_cases w
    exacts [e, e']
  have onX := ar_map s x (SimplexCategory.mkOfLe i j hij) 0 1 (Fin.zero_le _)
  have onY := ar_map s y (SimplexCategory.mkOfLe k l hkl) 0 1 (Fin.zero_le _)
  rw [← edges] at onY
  exact onX.symm.trans onY

theorem one_ne_zero' : (1 : Fin (n + 3)) ≠ 0 := fun bad => by
  have vals := congrArg Fin.val bad
  simp [Fin.ext_iff] at vals

theorem two_ne_zero' : (2 : Fin (n + 3)) ≠ 0 := fun bad => by
  have vals := congrArg Fin.val bad
  rw [Fin.val_two] at vals
  simp at vals

theorem one_ne_two' : (1 : Fin (n + 3)) ≠ 2 := fun bad => by
  have vals := congrArg Fin.val bad
  rw [Fin.val_two] at vals
  simp at vals

/-- A nonzero vertex of `Λ[n+2, 0]` other than `q`. It is also different from every `p ≤ q` for
which `p ≠ 1`. -/
def jOf (q : Fin (n + 3)) : Fin (n + 3) :=
  if q = 1 then 2 else 1

theorem jOf_ne_zero (q : Fin (n + 3)) : jOf q ≠ 0 := by
  unfold jOf
  split_ifs
  exacts [two_ne_zero', one_ne_zero']

theorem jOf_ne (q : Fin (n + 3)) : jOf q ≠ q := by
  unfold jOf
  split_ifs with hq
  · exact fun e => one_ne_two' (e.trans hq).symm
  · exact fun e => hq e.symm

/-- The vertex `p`, as a `0`-simplex of the horn. -/
def vtx (p : Fin (n + 3)) : (Λ[n + 2, 0] : SSet.{0}) _⦋0⦌ :=
  hs (SimplexCategory.const _ _ p)
    ⟨jOf p, jOf_ne_zero p, fun _ => (jOf_ne p).symm⟩

/-- The object of `C` to which `s` sends the vertex `p`. -/
def V (p : Fin (n + 3)) : C :=
  (s.app _ (vtx p)).obj 0

theorem obj_eq {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (i : Fin (m + 1)) :
    (s.app _ x).obj i = V s (x.1 i) := by
  have loops := ar_eq_of s x (vtx (x.1 i)) i i le_rfl 0 0 le_rfl rfl rfl
  exact congrArg Arrow.left loops

/-- The edge from `p` to `q`, as a `1`-simplex of the horn; it exists as soon as a nonzero vertex
different from both ends does. -/
def edg (p q : Fin (n + 3)) (hpq : p ≤ q)
    (hv : ∃ v, v ≠ 0 ∧ v ≠ p ∧ v ≠ q) :
    (Λ[n + 2, 0] : SSet.{0}) _⦋1⦌ :=
  hs (SimplexCategory.mkOfLe p q hpq) (by
    obtain ⟨v, v0, vp, vq⟩ := hv
    refine ⟨v, v0, fun i => ?_⟩
    fin_cases i
    exacts [vp.symm, vq.symm])

/-- The morphism `V p ⟶ V q` by which `s` acts on the edge from `p` to `q`. -/
def A (p q : Fin (n + 3)) (hpq : p ≤ q)
    (hv : ∃ v, v ≠ 0 ∧ v ≠ p ∧ v ≠ q) : V s p ⟶ V s q :=
  eqToHom (obj_eq s (edg p q hpq hv) 0).symm ≫
    (s.app _ (edg p q hpq hv)).map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom (obj_eq s (edg p q hpq hv) 1)

theorem ar_eq_A {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌)
    (i j : Fin (m + 1)) (hij : i ≤ j)
    (hv : ∃ v, v ≠ 0 ∧ v ≠ x.1 i ∧ v ≠ x.1 j) :
    ar s x i j hij =
      Arrow.mk (A s (x.1 i) (x.1 j) (stdSimplex.monotone_apply x.1 hij) hv) := by
  refine Eq.trans (ar_eq_of s x
    (edg (x.1 i) (x.1 j) (stdSimplex.monotone_apply x.1 hij) hv) i j hij 0 1
    (Fin.zero_le 1) rfl rfl) ?_
  exact (arrow_conj _ _ _).symm

theorem A_self (p : Fin (n + 3)) (hv : ∃ v, v ≠ 0 ∧ v ≠ p ∧ v ≠ p) :
    A s p p le_rfl hv = 𝟙 _ := by
  have loop := ar_eq_A s (vtx p) 0 0 le_rfl hv
  apply arrow_eq
  exact loop.symm.trans (congrArg Arrow.mk ((s.app _ (vtx p)).map_id 0))

theorem A_comp (p q r : Fin (n + 3)) (hpq : p ≤ q) (hqr : q ≤ r)
    (v : Fin (n + 3)) (v0 : v ≠ 0) (vp : v ≠ p) (vq : v ≠ q) (vr : v ≠ r) :
    A s p q hpq ⟨v, v0, vp, vq⟩ ≫ A s q r hqr ⟨v, v0, vq, vr⟩ =
      A s p r (hpq.trans hqr) ⟨v, v0, vp, vr⟩ := by
  -- since `v` is not one of its vertices, the triangle `p ≤ q ≤ r` belongs to the horn
  let tri := hs (SimplexCategory.mkOfLeComp p q r hpq hqr)
    ⟨v, v0, fun i => by
      fin_cases i
      exacts [vp.symm, vq.symm, vr.symm]⟩
  have side₁ := ar_eq_A s tri 0 1 (by decide) ⟨v, v0, vp, vq⟩
  have side₂ := ar_eq_A s tri 1 2 (by decide) ⟨v, v0, vq, vr⟩
  have side₃ := ar_eq_A s tri 0 2 (by decide) ⟨v, v0, vp, vr⟩
  have glue := congrArg Arrow.mk ((s.app _ tri).map_comp
    (homOfLE (by decide : (0 : Fin 3) ≤ 1)) (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  refine arrow_eq ?_
  refine (arrow_comp _ _ _ _ side₁.symm side₂.symm).trans ?_
  exact glue.symm.trans side₃

theorem jOf_ne_of {p q : Fin (n + 3)} (hp : p ≠ 1) (hpq : p ≤ q) :
    jOf q ≠ p := by
  unfold jOf
  split_ifs with hq
  · subst hq
    have small : p.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hpq
    intro e
    have vals := congrArg Fin.val e
    rw [Fin.val_two] at vals
    omega
  · exact hp.symm

theorem eq_zero_of_le_one {p : Fin (n + 3)} (hp : p ≠ 1) (hp' : p ≤ 1) :
    p = 0 := by
  have small : p.val ≤ 1 := by simpa [Fin.le_iff_val_le_val] using hp'
  have off : p.val ≠ 1 := fun e => hp (Fin.ext (by simpa using e))
  exact Fin.ext (by rw [Fin.val_zero]; omega)

end Horn

section Lift
variable {C B : Type} [Category.{0} C] [Category.{0} B] (F : C ⥤ B)

/-- A strongly `F`-coCartesian morphism gives an edge of the nerve of `C` that is coCartesian with
respect to `N(F)`. -/
theorem isCocartesianEdge_nerveMap {a b : C} (u : a ⟶ b)
    (hu : IsStrongCocart F u) :
    IsCocartesianEdge (nerveMap F)
      (ComposableArrows.mk₁ u : (nerve C) _⦋1⦌) := by
  intro n s t hst sq
  obtain ⟨H, rfl⟩ := yonedaEquiv.symm.surjective t
  -- what the commutative square says about arrows, objects and edges
  have overArr : ∀ {m : ℕ} (x : (Λ[n + 2, 0] : SSet.{0}) _⦋m⦌) (i j : Fin (m + 1))
      (hij : i ≤ j), Arrow.mk (F.map (ar s x i j hij).hom) =
        Arrow.mk (H.map (homOfLE (stdSimplex.monotone_apply x.1 hij))) := by
    intro m x i j hij
    exact congrArg
      (fun φ => Arrow.mk ((φ.app _ x : ComposableArrows B _).map (homOfLE hij))) sq.w
  have overObj : ∀ p, F.obj (V s p) = H.obj p := by
    intro p
    exact congrArg Arrow.left (overArr (vtx p) 0 0 le_rfl)
  have edgeArr : ∀ p q hpq hv,
      Arrow.mk (A s p q hpq hv) = ar s (edg p q hpq hv) 0 1 (Fin.zero_le 1) := by
    intro p q hpq hv
    exact (ar_eq_A s (edg p q hpq hv) 0 1 (Fin.zero_le 1) hv).symm
  have overEdge : ∀ p q hpq hv,
      Arrow.mk (F.map (A s p q hpq hv)) = Arrow.mk (H.map (homOfLE hpq)) := by
    intro p q hpq hv
    exact (arrow_map F (ar_eq_A s (edg p q hpq hv) 0 1 (Fin.zero_le 1) hv).symm).trans
      (overArr (edg p q hpq hv) 0 1 (Fin.zero_le 1))
  -- the first edge of the horn is `u`, so it has the universal property
  have miss01 : ∃ v, v ≠ 0 ∧ v ≠ (0 : Fin (n + 3)) ∧ v ≠ 1 :=
    ⟨2, two_ne_zero', two_ne_zero', fun e => one_ne_two' e.symm⟩
  have strong : IsStrongCocart F (A s 0 1 (Fin.zero_le 1) miss01) := by
    have first_edge : horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem <| Finset.mem_insert_self _ _]
        exact Finset.card_le_two.trans (by omega)) = edg 0 1 (Fin.zero_le 1) miss01 := by
      refine Subtype.ext (DFunLike.ext _ _ fun w => ?_)
      fin_cases w <;> rfl
    have is_u : Arrow.mk (A s 0 1 (Fin.zero_le 1) miss01) = Arrow.mk u := by
      refine (edgeArr 0 1 (Fin.zero_le 1) miss01).trans ?_
      unfold ar
      rw [← first_edge, hst]
      rfl
    exact @IsStrongCocart.of_arrow C B _ _ F _ _ _ _ _ _ hu is_u
  -- use it to produce the morphisms that start at the vertex `1`
  let base : ∀ q, (1 : Fin (n + 3)) ≤ q → (F.obj (V s 1) ⟶ F.obj (V s q)) :=
    fun q hq => eqToHom (overObj 1) ≫ H.map (homOfLE hq) ≫ eqToHom (overObj q).symm
  have miss0 : ∀ q : Fin (n + 3), ∃ v, v ≠ 0 ∧ v ≠ (0 : Fin (n + 3)) ∧ v ≠ q :=
    fun q => ⟨jOf q, jOf_ne_zero q, jOf_ne_zero q, jOf_ne q⟩
  have extend : ∀ q (hq : (1 : Fin (n + 3)) ≤ q), ∃! k : V s 1 ⟶ V s q,
      A s 0 1 (Fin.zero_le 1) miss01 ≫ k = A s 0 q (Fin.zero_le q) (miss0 q) ∧
        F.map k = base q hq := by
    intro q hq
    refine strong _ _ (arrow_eq ?_)
    refine (arrow_comp _ _ _ _ (overEdge _ _ _ _) (arrow_conj _ _ _)).trans ?_
    refine Eq.trans ?_ (overEdge _ _ _ _).symm
    exact congrArg Arrow.mk (H.map_comp _ _).symm
  choose L hL using extend
  -- the morphism `V p ⟶ V q` of the filler, for every `p ≤ q`
  let mor : ∀ p q : Fin (n + 3), p ≤ q → (V s p ⟶ V s q) := fun p q hpq =>
    if hp : p = 1 then eqToHom (congrArg (V s) hp) ≫ L q (hp ▸ hpq)
    else A s p q hpq ⟨jOf q, jOf_ne_zero q, jOf_ne_of hp hpq, jOf_ne q⟩
  have mor_one : ∀ q hq, mor 1 q hq = L q hq := by
    intro q hq
    simp only [mor, dif_pos rfl, eqToHom_refl, Category.id_comp]
  have mor_ne : ∀ p q hpq (hp : p ≠ 1), mor p q hpq =
      A s p q hpq ⟨jOf q, jOf_ne_zero q, jOf_ne_of hp hpq, jOf_ne q⟩ := by
    intro p q hpq hp
    simp only [mor, dif_neg hp]
  have over_mor : ∀ p q hpq,
      Arrow.mk (F.map (mor p q hpq)) = Arrow.mk (H.map (homOfLE hpq)) := by
    intro p q hpq
    by_cases hp : p = 1
    · subst hp
      rw [mor_one, (hL q hpq).1.2, arrow_conj]
    · rw [mor_ne p q hpq hp]
      exact overEdge _ _ _ _
  -- the filler has the prescribed value on each edge of the horn
  have mor_horn : ∀ p q hpq (v : Fin (n + 3)) (v0 : v ≠ 0) (vp : v ≠ p) (vq : v ≠ q),
      mor p q hpq = A s p q hpq ⟨v, v0, vp, vq⟩ := by
    intro p q hpq v v0 vp vq
    by_cases hp : p = 1
    · subst hp
      rw [mor_one]
      refine ((hL q hpq).2 _ ⟨?_, ?_⟩).symm
      · exact A_comp s 0 1 q (Fin.zero_le 1) hpq v v0 v0 vp vq
      · exact arrow_eq ((overEdge _ _ _ _).trans (arrow_conj _ _ _).symm)
    · exact mor_ne p q hpq hp
  have from0 : ∀ q r (hqr : q ≤ r),
      A s 0 q (Fin.zero_le q) (miss0 q) ≫ mor q r hqr =
        A s 0 r (Fin.zero_le r) (miss0 r) := by
    intro q r hqr
    by_cases hq : q = 1
    · subst hq
      rw [mor_one]
      exact (hL r hqr).1.1
    · rw [mor_ne q r hqr hq]
      exact A_comp s 0 q r _ hqr (jOf r) (jOf_ne_zero r) (jOf_ne_zero r)
        (jOf_ne_of hq hqr) (jOf_ne r)
  let full : ComposableArrows C (n + 2) :=
    { obj := V s
      map := fun {p q} θ => mor p q (leOfHom θ)
      map_id := fun p => by
        by_cases hp : p = 1
        · subst hp
          rw [mor_one]
          refine ((hL 1 le_rfl).2 _ ⟨Category.comp_id _, ?_⟩).symm
          simp only [base]
          erw [H.map_id]
          simp
        · rw [mor_ne p p le_rfl hp]
          exact A_self s p _
      map_comp := fun {p q r} θ κ => by
        have hpq := leOfHom θ
        have hqr := leOfHom κ
        by_cases hp : p = 1
        · subst hp
          rw [mor_one, mor_one]
          refine ((hL r _).2 _ ⟨?_, ?_⟩).symm
          · rw [← Category.assoc, (hL q hpq).1.1]
            exact from0 q r hqr
          · refine arrow_eq ?_
            rw [Functor.map_comp]
            refine (arrow_comp _ _ (H.map (homOfLE hpq)) _ ?_ (over_mor q r hqr)).trans ?_
            · rw [← mor_one q hpq]
              exact over_mor 1 q hpq
            · exact (congrArg Arrow.mk (H.map_comp _ _).symm).trans
                (arrow_conj _ _ _).symm
        · by_cases hq : q = 1
          · subst hq
            obtain rfl := eq_zero_of_le_one hp hpq
            rw [mor_ne 0 r _ hp, mor_ne 0 1 _ hp, mor_one]
            exact (hL r hqr).1.1.symm
          · rw [mor_ne p q hpq hp, mor_ne q r hqr hq, mor_ne p r _ hp]
            exact (A_comp s p q r hpq hqr (jOf r) (jOf_ne_zero r)
              (jOf_ne_of hp (hpq.trans hqr)) (jOf_ne_of hq hqr) (jOf_ne r)).symm }
  refine CommSq.HasLift.mk' (CommSq.LiftStruct.mk
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋n + 2⦌)).symm full) ?_ ?_)
  · -- upper triangle: restriction to the horn gives back `s`
    ext k x
    obtain ⟨⟨d⟩⟩ := k
    obtain ⟨v, v0, hv⟩ := (mem_horn_iff_notMem_range _ _).1 x.2
    have miss : ∀ i, v ≠ x.1 i := fun i e => hv ⟨i, e.symm⟩
    change (_ : ComposableArrows C d) = _
    refine CategoryTheory.Functor.ext (fun i => (obj_eq s x i).symm) (fun i j θ => ?_)
    obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 ((congrArg Arrow.mk
      (mor_horn (x.1 i) (x.1 j) (stdSimplex.monotone_apply x.1 (leOfHom θ)) v v0
        (miss i) (miss j))).trans
          (ar_eq_A s x i j (leOfHom θ) ⟨v, v0, miss i, miss j⟩).symm)
    exact e
  · -- lower triangle: the image under `F` is `H`
    apply SSet.yonedaEquiv.injective
    simp only [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    change (_ : ComposableArrows B (n + 2)) = _
    refine CategoryTheory.Functor.ext (fun p => overObj p) (fun p q θ => ?_)
    obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (over_mor p q (leOfHom θ))
    exact e

end Lift

section Transfer

/-- The comparison map from `K` to its universe lift. -/
def up (K : SSet.{0}) :
    K ⟶ uliftFunctor.{0}.obj K where
  app _ := TypeCat.ofHom ULift.up

/-- The comparison map from the universe lift of `K` back to `K`. -/
def down (K : SSet.{0}) :
    uliftFunctor.{0}.obj K ⟶ K where
  app _ := TypeCat.ofHom ULift.down

theorem up_down (K : SSet.{0}) : up K ≫ down K = 𝟙 K := rfl

theorem down_up (K : SSet.{0}) : down K ≫ up K = 𝟙 _ := rfl

theorem isCocartesianEdge_comp_up {K L : SSet.{0}} (q : K ⟶ L) (s : K _⦋1⦌)
    (cocart : IsCocartesianEdge q s) :
    IsCocartesianEdge (q ≫ up L) s := by
  intro n upper lower first sq
  have lowered : upper ≫ q = Λ[n + 2, 0].ι ≫ lower ≫ down L := by
    calc upper ≫ q = (upper ≫ q ≫ up L) ≫ down L := by
          rw [Category.assoc, Category.assoc, up_down, Category.comp_id]
      _ = (Λ[n + 2, 0].ι ≫ lower) ≫ down L := by rw [sq.w]
      _ = Λ[n + 2, 0].ι ≫ lower ≫ down L := Category.assoc _ _ _
  obtain ⟨⟨filler⟩⟩ := cocart n upper (lower ≫ down L) first ⟨lowered⟩
  have over : filler.l ≫ q ≫ up L = lower := by
    rw [← Category.assoc, filler.fac_right, Category.assoc, down_up, Category.comp_id]
  exact CommSq.HasLift.mk' (CommSq.LiftStruct.mk filler.l filler.fac_left over)

end Transfer

end NerveLift

namespace ThinSSet

/-- The `j`-th vertex of the simplex `s`. -/
def vtx {K : SSet.{u}} {d : ℕ} (s : K _⦋d⦌) (j : Fin (d + 1)) : K _⦋0⦌ :=
  K.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ j).op s

theorem vtx_app {K L : SSet.{u}} (p : K ⟶ L) {d : ℕ} (s : K _⦋d⦌) (j : Fin (d + 1)) :
    p.app _ (vtx s j) = vtx (p.app _ s) j := by
  unfold vtx
  exact NatTrans.naturality_apply p _ s

theorem vtx_map {K : SSet.{u}} {c d : ℕ} (θ : ⦋c⦌ ⟶ ⦋d⦌) (s : K _⦋d⦌)
    (j : Fin (c + 1)) :
    vtx (K.map θ.op s) j = vtx s (θ.toOrderHom j) := by
  unfold vtx
  simp only [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]

theorem vtx_zero {K : SSet.{u}} (v : K _⦋0⦌) (j : Fin 1) : vtx v j = v := by
  have only : j = 0 := Subsingleton.elim j 0
  subst only
  rw [vtx, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- The constant `1`-simplex on a vertex `v`. -/
def degEdge {K : SSet.{u}} (v : K _⦋0⦌) : K _⦋1⦌ :=
  K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

theorem vtx_degEdge {K : SSet.{u}} (v : K _⦋0⦌) (j : Fin 2) :
    vtx (degEdge v) j = v := by
  unfold degEdge
  rw [vtx_map, vtx_zero]

theorem yonedaEquiv_symm_app_vtx {K : SSet.{u}} {d : ℕ} (s : K _⦋d⦌)
    (j : Fin (d + 1)) :
    (yonedaEquiv.symm s).app _ (stdSimplex.obj₀Equiv.symm j) = vtx s j := rfl

/-- *Separatedness* of `S`: two maps into `S` that agree on all vertices are equal. -/
def Sep (S : SSet.{u}) : Prop :=
  ∀ ⦃K : SSet.{u}⦄ (p q : K ⟶ S), (∀ v : K _⦋0⦌, p.app _ v = q.app _ v) → p = q

theorem Sep.ext {S : SSet.{u}} (sepS : Sep S) {d : ℕ} {s t : S _⦋d⦌}
    (same : ∀ j, vtx s j = vtx t j) :
    s = t := by
  have maps := sepS (yonedaEquiv.symm s) (yonedaEquiv.symm t) (fun v => by
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    exact same j)
  exact yonedaEquiv.symm.injective maps

/-- Thinness of `S` with respect to a transitive relation `R` on its vertices: `S` is separated,
the endpoints of each edge are `R`-related, and a function on vertices which sends edges to
`R`-related pairs comes from a (necessarily unique) simplicial map. -/
structure Thin (S : SSet.{u}) where
  /-- The underlying relation between vertices of `S`. -/
  R : S _⦋0⦌ → S _⦋0⦌ → Prop
  sep : Sep S
  rel (s : S _⦋1⦌) : R (vtx s 0) (vtx s 1)
  trans {a b c : S _⦋0⦌} : R a b → R b c → R a c
  /-- The simplicial map extending a function on vertices. -/
  lift {A : SSet.{u}} (val : A _⦋0⦌ → S _⦋0⦌)
    (hval : ∀ s : A _⦋1⦌, R (val (vtx s 0)) (val (vtx s 1))) : A ⟶ S
  lift_app {A : SSet.{u}} (val : A _⦋0⦌ → S _⦋0⦌)
    (hval : ∀ s : A _⦋1⦌, R (val (vtx s 0)) (val (vtx s 1)))
    (v : A _⦋0⦌) : (lift val hval).app _ v = val v

theorem Thin.refl {S : SSet.{u}} (tS : Thin S) (v : S _⦋0⦌) : tS.R v v := by
  have loop := tS.rel (degEdge v)
  rw [vtx_degEdge, vtx_degEdge] at loop
  exact loop

theorem Thin.rel_app {K S : SSet.{u}} (tS : Thin S) (p : K ⟶ S) (s : K _⦋1⦌) :
    tS.R (p.app _ (vtx s 0)) (p.app _ (vtx s 1)) := by
  rw [vtx_app, vtx_app]
  exact tS.rel (p.app _ s)

theorem nerve_vtx {O : Type u} [Preorder O] {d : ℕ} (s : (nerve O) _⦋d⦌)
    (j : Fin (d + 1)) :
    nerveEquiv (vtx s j) = s.obj j := rfl

theorem nerve_ext {O : Type u} [Preorder O] {d : ℕ} {s t : (nerve O) _⦋d⦌}
    (same : ∀ j, s.obj j = t.obj j) : s = t := by
  refine _root_.CategoryTheory.Functor.ext same (fun _ _ _ => ?_)
  exact Subsingleton.elim _ _

/-- The `d`-simplex of the nerve obtained by applying an edgewise monotone vertex function to the
vertices of `s`. -/
def nerveLiftApp {O : Type u} [Preorder O] {K : SSet.{u}} (val : K _⦋0⦌ → O)
    (hval : ∀ s : K _⦋1⦌, val (vtx s 0) ≤ val (vtx s 1)) (d : ℕ)
    (s : K _⦋d⦌) : (nerve O) _⦋d⦌ :=
  Monotone.functor (f := fun j : Fin (d + 1) => val (vtx s j)) (fun i j hij => by
    have step := hval (K.map (SimplexCategory.mkOfLe i j hij).op s)
    rw [vtx_map, vtx_map] at step
    exact step)

/-- Nerves of preorders are thin, the relation being the order itself. -/
def thinNerve (O : Type u) [Preorder O] : Thin (nerve O) where
  R v w := nerveEquiv v ≤ nerveEquiv w
  sep K p q agree := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_)
    exact nerve_ext fun j => by
      rw [← nerve_vtx, ← nerve_vtx]
      rw [← vtx_app, ← vtx_app, agree]
  rel s := leOfHom (s.map (homOfLE (Fin.zero_le 1)))
  trans := le_trans
  lift {K} val hval :=
    { app d := ↾fun s => nerveLiftApp (fun v => nerveEquiv (val v)) hval d.unop.len s
      naturality := by
        rintro ⟨⟨c⟩⟩ ⟨⟨d⟩⟩ θ
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        exact nerve_ext fun j => by
          change nerveEquiv (val (vtx (K.map θ.unop.op s) j)) = nerveEquiv (val (vtx s _))
          rw [vtx_map]
          rfl }
  lift_app val hval v := by
    apply nerveEquiv.injective
    change nerveEquiv (val (vtx v 0)) = _
    rw [vtx_zero]

/-- The unique vertex of the standard `0`-simplex. -/
abbrev pt :
    (Δ[0] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm 0

theorem eq_pt (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt := by
  apply stdSimplex.obj₀Equiv.injective
  exact (Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm

theorem comp_app_apply {K L M : SSet.{u}} (p : K ⟶ L) (q : L ⟶ M)
    {d : SimplexCategoryᵒᵖ} (s : K.obj d) :
    (p ≫ q).app _ s = q.app _ (p.app _ s) := rfl

theorem const_app_zero {K L : SSet.{u}} (w : L _⦋0⦌) (v : K _⦋0⦌) :
    (const w : K ⟶ L).app _ v = w :=
  vtx_zero w 0

theorem yonedaEquiv_symm_app_zero {K : SSet.{u}} (v : K _⦋0⦌)
    (o : (Δ[0] : SSet.{u}) _⦋0⦌) :
    (yonedaEquiv.symm v).app _ o = v := by
  rw [eq_pt o]
  exact (yonedaEquiv_symm_app_vtx v 0).trans (vtx_zero v 0)

theorem yonedaEquiv_symm_comp' {K L : SSet.{u}} {d : ℕ} (s : K _⦋d⦌) (p : K ⟶ L) :
    yonedaEquiv.symm s ≫ p = yonedaEquiv.symm (p.app _ s) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The standard `0`-simplex is thin for the total relation. -/
def thinPoint :
    Thin (Δ[0] : SSet.{u}) where
  R _ _ := True
  sep _ p q _ := stdSimplex.isTerminalObj₀.hom_ext p q
  rel _ := trivial
  trans _ _ := trivial
  lift {K} _ _ := stdSimplex.isTerminalObj₀.from K
  lift_app val _ v := (eq_pt _).trans (eq_pt (val v)).symm

theorem pullback_cond_app {K L M : SSet.{u}} (f : K ⟶ M) (g : L ⟶ M)
    {d : SimplexCategoryᵒᵖ} (s : (pullback f g).obj d) :
    f.app _ ((pullback.fst f g).app _ s) = g.app _ ((pullback.snd f g).app _ s) := by
  have square := NatTrans.congr_app (pullback.condition (f := f) (g := g)) d
  exact ConcreteCategory.congr_hom square s

theorem pullback_ext' {K L M : SSet.{u}} {f : K ⟶ M} {g : L ⟶ M} {d : ℕ}
    {s t : (pullback f g) _⦋d⦌}
    (left : (pullback.fst f g).app _ s = (pullback.fst f g).app _ t)
    (right : (pullback.snd f g).app _ s = (pullback.snd f g).app _ t) : s = t := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', left]
  · rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', right]

/-- The vertex of `K ×_M L` determined by vertices `v` and `w` with the same image in `M`. -/
def pullbackVertex {K L M : SSet.{u}} {f : K ⟶ M} {g : L ⟶ M}
    (v : K _⦋0⦌) (w : L _⦋0⦌) (same : f.app _ v = g.app _ w) :
    (pullback f g) _⦋0⦌ :=
  yonedaEquiv (pullback.lift
    (yonedaEquiv.symm v) (yonedaEquiv.symm w)
    (by rw [yonedaEquiv_symm_comp', yonedaEquiv_symm_comp', same]))

theorem pullbackVertex_fst {K L M : SSet.{u}} {f : K ⟶ M} {g : L ⟶ M}
    (v : K _⦋0⦌) (w : L _⦋0⦌) (same : f.app _ v = g.app _ w) :
    (pullback.fst f g).app _ (pullbackVertex v w same) = v := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]

theorem pullbackVertex_snd {K L M : SSet.{u}} {f : K ⟶ M} {g : L ⟶ M}
    (v : K _⦋0⦌) (w : L _⦋0⦌) (same : f.app _ v = g.app _ w) :
    (pullback.snd f g).app _ (pullbackVertex v w same) = w := by
  unfold pullbackVertex
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- If `K` and `L` are thin and `M` is separated, then `K ×_M L` is thin for the componentwise
relation. -/
def thinPullback {K L M : SSet.{u}} (f : K ⟶ M) (g : L ⟶ M)
    (tK : Thin K) (tL : Thin L) (sepM : Sep M) :
    Thin (pullback f g) where
  R v w :=
    tK.R ((pullback.fst f g).app _ v) ((pullback.fst f g).app _ w) ∧
      tL.R ((pullback.snd f g).app _ v) ((pullback.snd f g).app _ w)
  sep _ p q agree := by
    refine pullback.hom_ext (tK.sep _ _ fun v => ?_) (tL.sep _ _ fun v => ?_)
    · simp only [comp_app_apply, agree]
    · simp only [comp_app_apply, agree]
  rel s := ⟨tK.rel_app (pullback.fst f g) s, tL.rel_app (pullback.snd f g) s⟩
  trans r r' := ⟨tK.trans r.1 r'.1, tL.trans r.2 r'.2⟩
  lift val hval :=
    pullback.lift (tK.lift (fun v => (pullback.fst f g).app _ (val v)) fun s => (hval s).1)
      (tL.lift (fun v => (pullback.snd f g).app _ (val v)) fun s => (hval s).2)
      (sepM _ _ fun v => by
        simp only [comp_app_apply, tK.lift_app, tL.lift_app, pullback_cond_app])
  lift_app val hval v := by
    refine pullback_ext' ?_ ?_
    · rw [← comp_app_apply, pullback.lift_fst, tK.lift_app]
    · rw [← comp_app_apply, pullback.lift_snd, tL.lift_app]

theorem sep_tensor {K L : SSet.{u}} (sepK : Sep K) (sepL : Sep L) : Sep (K ⊗ L) := by
  intro M p q agree
  refine CartesianMonoidalCategory.hom_ext _ _ (sepK _ _ fun v => ?_) (sepL _ _ fun v => ?_)
  · simp only [comp_app_apply, agree]
  · simp only [comp_app_apply, agree]

/-- The simplex of `K ⊗ L` with components `s` and `t`. -/
abbrev pair {K L : SSet.{u}} {d : ℕ} (s : K _⦋d⦌) (t : L _⦋d⦌) :
    (K ⊗ L) _⦋d⦌ :=
  (s, t)

theorem vtx_pair {K L : SSet.{u}} {d : ℕ} (s : K _⦋d⦌) (t : L _⦋d⦌)
    (j : Fin (d + 1)) :
    vtx (pair s t) j = pair (vtx s j) (vtx t j) := rfl

theorem whiskerLeft_app_pair {K L M : SSet.{u}} (p : L ⟶ M) {d : ℕ}
    (s : K _⦋d⦌) (t : L _⦋d⦌) :
    (K ◁ p).app _ (pair s t) = pair s (p.app _ t) := rfl

/-- Data exhibiting `W` as an exponential `S^J`: maps into `W` correspond naturally to maps
`J ⊗ - ⟶ S`. -/
structure ExpData (W J S : SSet.{u}) where
  /-- The bijection between maps into `W` and their transposes. -/
  Φ {A : SSet.{u}} : (A ⟶ W) ≃ (J ⊗ A ⟶ S)
  nat {A B : SSet.{u}} (p : A ⟶ B) (q : B ⟶ W) :
    Φ (p ≫ q) = J ◁ p ≫ Φ q

namespace ExpData

variable {W J S : SSet.{u}} (D : ExpData W J S)

/-- The value at the vertex `j` of `J` of a vertex `w` of `S^J`. -/
def ev (j : J _⦋0⦌) (w : W _⦋0⦌) : S _⦋0⦌ :=
  (D.Φ (yonedaEquiv.symm w)).app _ (pair j pt)

theorem Φ_app {K : SSet.{u}} (p : K ⟶ W) (j : J _⦋0⦌) (v : K _⦋0⦌) :
    (D.Φ p).app _ (pair j v) = D.ev j (p.app _ v) := by
  symm
  rw [ev, ← yonedaEquiv_symm_comp', D.nat, comp_app_apply,
    whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem ext₀ (sepS : Sep S) {w w' : W _⦋0⦌}
    (same : ∀ j, D.ev j w = D.ev j w') : w = w' := by
  have transposes := sepS (D.Φ (yonedaEquiv.symm w)) (D.Φ (yonedaEquiv.symm w')) fun v => by
    rw [show v = pair v.1 v.2 from rfl, D.Φ_app, D.Φ_app, yonedaEquiv_symm_app_zero,
      yonedaEquiv_symm_app_zero, same]
  have maps := D.Φ.injective transposes
  exact yonedaEquiv.symm.injective maps

theorem rel_ev (tS : Thin S) (w : W _⦋0⦌) (s : J _⦋1⦌) :
    tS.R (D.ev (vtx s 0) w) (D.ev (vtx s 1) w) := by
  have along := tS.rel_app (D.Φ (yonedaEquiv.symm w)) (pair s (degEdge pt))
  rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge] at along
  exact along

/-- An exponential `S^J` with `S` thin is again thin; vertices are compared pointwise on `J`. -/
def thin (tS : Thin S) : Thin W where
  R w w' := ∀ j, tS.R (D.ev j w) (D.ev j w')
  sep _ p q agree := by
    refine D.Φ.injective (tS.sep _ _ fun v => ?_)
    rw [show v = pair v.1 v.2 from rfl, D.Φ_app, D.Φ_app, agree]
  rel s j := by
    have along := tS.rel_app (D.Φ (𝟙 W)) (pair (degEdge j) s)
    rw [vtx_pair, vtx_pair, vtx_degEdge, vtx_degEdge, D.Φ_app, D.Φ_app] at along
    exact along
  trans r r' j := tS.trans (r j) (r' j)
  lift {K} val hval :=
    D.Φ.symm (tS.lift (fun v : (J ⊗ K) _⦋0⦌ => D.ev v.1 (val v.2)) fun s =>
      tS.trans (hval s.2 (vtx s.1 0)) (D.rel_ev tS (val (vtx s.2 1)) s.1))
  lift_app val hval v := by
    refine D.ext₀ tS.sep fun j => ?_
    rw [← D.Φ_app, Equiv.apply_symm_apply, tS.lift_app]

/-- A map `p : J ⟶ S`, regarded as a vertex of `S^J`. -/
def vert (p : J ⟶ S) : W _⦋0⦌ :=
  yonedaEquiv (D.Φ.symm (fst J Δ[0] ≫ p))

theorem ev_vert (p : J ⟶ S) (j : J _⦋0⦌) :
    D.ev j (D.vert p) = p.app _ j := by
  rw [ev, vert, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rfl

end ExpData

/-- The internal hom `ihom J S` as an exponential, by currying. -/
def expIhom (J S : SSet.{u}) : ExpData ((ihom J).obj S) J S where
  Φ :=
    { toFun := uncurry
      invFun := curry
      left_inv := curry_uncurry
      right_inv := uncurry_curry }
  nat p q := uncurry_natural_left p q

/-- The simplicial mapping object `sHom J S` as an exponential. -/
def expSHom (J S : SSet.{u}) : ExpData (sHom J S) J S where
  Φ {K} := (Functor.functorHomEquiv J S K).trans (Functor.homObjEquiv J S K)
  nat _ _ := rfl

theorem expIhom_ev {J S : SSet.{u}} (j : J _⦋0⦌) (w : ((ihom J).obj S) _⦋0⦌) :
    (expIhom J S).ev j w = ((ihom.ev J).app S).app _ (pair j w) := by
  unfold ExpData.ev
  change (uncurry (yonedaEquiv.symm w)).app _ (pair j pt) = _
  rw [uncurry_eq, comp_app_apply]
  rw [whiskerLeft_app_pair, yonedaEquiv_symm_app_zero]

theorem lift_const_ev_app {J S : SSet.{u}} (j : J _⦋0⦌) (w : ((ihom J).obj S) _⦋0⦌) :
    (lift (const j) (𝟙 _) ≫ (ihom.ev J).app S).app _ w = (expIhom J S).ev j w := by
  rw [expIhom_ev]
  change ((ihom.ev J).app S).app _ (pair ((const j).app _ w) w) = _
  rw [const_app_zero]

/-- In a thin simplicial set, the `1`-simplex from `x` to `y` given by a proof of `R x y`. -/
def edgeMap {S : SSet.{u}} (tS : Thin S) {x y : S _⦋0⦌} (hxy : tS.R x y) :
    Δ[1] ⟶ S :=
  tS.lift (fun v => if stdSimplex.obj₀Equiv v = 0 then x else y) fun s => by
    have mono : stdSimplex.obj₀Equiv (vtx s 0) ≤ stdSimplex.obj₀Equiv (vtx s 1) :=
      stdSimplex.monotone_apply s (Fin.zero_le 1)
    generalize stdSimplex.obj₀Equiv (vtx s 0) = i at *
    generalize stdSimplex.obj₀Equiv (vtx s 1) = j at *
    fin_cases i <;> fin_cases j <;> simp_all [tS.refl]

theorem edgeMap_zero {S : SSet.{u}} (tS : Thin S) {x y : S _⦋0⦌} (hxy : tS.R x y) :
    (edgeMap tS hxy).app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
  unfold edgeMap
  rw [tS.lift_app]
  simp only [Equiv.apply_symm_apply, if_pos]

theorem edgeMap_one {S : SSet.{u}} (tS : Thin S) {x y : S _⦋0⦌} (hxy : tS.R x y) :
    (edgeMap tS hxy).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
  unfold edgeMap
  rw [tS.lift_app]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- In a thin simplicial set, a vertex that is related to every vertex is initial. -/
theorem isHomInitial_of_thin {S : SSet.{u}} (tS : Thin S) (x : S _⦋0⦌)
    (least : ∀ y, tS.R x y) : IsHomInitial S x := fun y => by
  let D := expIhom Δ[1] S
  let ends : (ihom Δ[1]).obj S ⟶ S ⊗ S :=
    lift
      (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app S)
      (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app S)
  let xy : Δ[0] ⟶ S ⊗ S := lift (const x) (const y)
  change trivialFibrations (toUnit (pullback ends xy))
  have ends_app (w : ((ihom Δ[1]).obj S) _⦋0⦌) : ends.app _ w =
      pair (D.ev (stdSimplex.obj₀Equiv.symm 0) w) (D.ev (stdSimplex.obj₀Equiv.symm 1) w) :=
    Prod.ext (lift_const_ev_app _ w) (lift_const_ev_app _ w)
  have xy_app (o : (Δ[0] : SSet.{u}) _⦋0⦌) : xy.app _ o = pair x y := by
    change pair ((const x : Δ[0] ⟶ S).app _ o) ((const y : Δ[0] ⟶ S).app _ o) = pair x y
    rw [const_app_zero, const_app_zero]
  -- A vertex of the fibre is an edge that starts at `x` and stops at `y`.
  have endpoints (v : (pullback ends xy) _⦋0⦌) :
      D.ev (stdSimplex.obj₀Equiv.symm 0) ((pullback.fst ends xy).app _ v) = x ∧
        D.ev (stdSimplex.obj₀Equiv.symm 1) ((pullback.fst ends xy).app _ v) = y := by
    have glue := pullback_cond_app ends xy v
    rw [ends_app, xy_app] at glue
    exact ⟨congrArg Prod.fst glue, congrArg Prod.snd glue⟩
  -- Hence the fibre has at most one vertex.
  have unique (v v' : (pullback ends xy) _⦋0⦌) : v = v' := by
    refine pullback_ext' (D.ext₀ tS.sep fun o => ?_) ((eq_pt _).trans (eq_pt _).symm)
    obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
    fin_cases a
    · exact (endpoints v).1.trans (endpoints v').1.symm
    · exact (endpoints v).2.trans (endpoints v').2.symm
  -- It has one because `x` is related to `y`.
  let arrow := edgeMap tS (least y)
  have starts : D.ev (stdSimplex.obj₀Equiv.symm 0) (D.vert arrow) = x := by
    rw [D.ev_vert, edgeMap_zero]
  have stops : D.ev (stdSimplex.obj₀Equiv.symm 1) (D.vert arrow) = y := by
    rw [D.ev_vert, edgeMap_one]
  let v₀ : (pullback ends xy) _⦋0⦌ := pullbackVertex (D.vert arrow) pt (by
    rw [ends_app, xy_app, starts, stops])
  have tFib : Thin (pullback ends xy) :=
    thinPullback _ _ (D.thin tS) thinPoint (sep_tensor tS.sep tS.sep)
  have terminal : IsTerminal (pullback ends xy) := IsTerminal.ofUniqueHom
    (fun L => tFib.lift (fun _ => v₀) fun _ => tFib.refl _)
    fun L m => tFib.sep _ _ fun l => unique _ _
  have iso : IsIso (toUnit (pullback ends xy)) :=
    ⟨⟨terminal.from _, terminal.hom_ext _ _,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _⟩⟩
  refine MorphismProperty.rlp_of_isIso _ _

theorem ExpData.ev_symm_app {W J S K : SSet.{u}} (D : ExpData W J S)
    (m : J ⊗ K ⟶ S) (j : J _⦋0⦌) (v : K _⦋0⦌) :
    D.ev j ((D.Φ.symm m).app _ v) = m.app _ (pair j v) := by
  rw [← D.Φ_app, Equiv.apply_symm_apply]

theorem expIhom_ev_map {J S S' : SSet.{u}} (m : S ⟶ S') (j : J _⦋0⦌)
    (w : ((ihom J).obj S) _⦋0⦌) :
    (expIhom J S').ev j (((ihom J).map m).app _ w) = m.app _ ((expIhom J S).ev j w) := by
  rw [expIhom_ev, expIhom_ev]
  have square := NatTrans.congr_app (ihom.ev_naturality J m) (op ⦋0⦌)
  exact ConcreteCategory.congr_hom square (@pair J ((ihom J).obj S) 0 j w)

theorem evS_evVertex (S : SSet.{u}) (i : Fin 2) (w : (sHom Δ[1] S) _⦋0⦌) :
    (expSHom Δ[0] S).ev pt ((S.evVertex i).app _ w) =
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm i) w := by
  have unfolded : (expSHom Δ[0] S).ev pt ((S.evVertex i).app _ w) = (expSHom Δ[1] S).ev
      ((const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]).app _ pt) w := rfl
  rw [unfolded, const_app_zero]

theorem evS_toE (S : SSet.{u}) (v : S _⦋0⦌) :
    (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ v) = v := by
  obtain ⟨r, hr⟩ : ∃ r : op ⦋0⦌ ⟶ op ⦋0⦌,
      (expSHom Δ[0] S).ev pt (S.toEHomStdSimplexZero.app _ v) = S.map r v := ⟨_, rfl⟩
  have trivial_r : r = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hr, trivial_r, Functor.map_id_apply]

section Cocone

variable {J S : SSet.{u}} (g : J ⟶ S)

theorem cocone_leg (c : (coconeSpace g) _⦋0⦌) (j : J _⦋0⦌) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 0)
        ((expIhom J _).ev j (coconeLegs c)) = g.app _ j ∧
      (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm 1)
        ((expIhom J _).ev j (coconeLegs c)) = coconeApex c := by
  have glue := pullback_cond_app _ _ c
  have diagram : diagramVertex (g ≫ S.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] S)).vert (g ≫ S.toEHomStdSimplexZero) := rfl
  constructor
  · have starts : ((ihom J).map (S.evVertex 0)).app _ (coconeLegs c) =
        (const (diagramVertex (g ≫ S.toEHomStdSimplexZero))).app _ (coconeApex c) :=
      congrArg Prod.fst glue
    have at_j := congrArg (fun z => (expSHom Δ[0] S).ev pt ((expIhom J _).ev j z)) starts
    dsimp only at at_j
    rw [expIhom_ev_map, evS_evVertex, const_app_zero, diagram,
      ExpData.ev_vert, comp_app_apply, evS_toE] at at_j
    exact at_j
  · have stops : ((ihom J).map (S.evVertex 1)).app _ (coconeLegs c) =
        ((expIhom J (sHom Δ[0] S)).Φ.symm (snd J S ≫ S.toEHomStdSimplexZero)).app _
          (coconeApex c) :=
      congrArg Prod.snd glue
    have at_j := congrArg (fun z => (expSHom Δ[0] S).ev pt ((expIhom J _).ev j z)) stops
    dsimp only at at_j
    rw [expIhom_ev_map, evS_evVertex, ExpData.ev_symm_app, comp_app_apply] at at_j
    exact at_j.trans (evS_toE S _)

/-- The cocone spaces of diagrams in a thin simplicial set are thin. -/
def thinCocone (tS : Thin S) : Thin (coconeSpace g) :=
  thinPullback _ _ ((expIhom J _).thin ((expSHom Δ[1] S).thin tS)) tS
    (sep_tensor ((expIhom J _).thin ((expSHom Δ[0] S).thin tS)).sep
      ((expIhom J _).thin ((expSHom Δ[0] S).thin tS)).sep)

/-- To relate two cocones in a thin simplicial set, it is enough to relate their apexes. -/
theorem thinCocone_rel (tS : Thin S) (c c' : (coconeSpace g) _⦋0⦌)
    (apexes : tS.R (coconeApex c) (coconeApex c')) : (thinCocone g tS).R c c' := by
  refine ⟨fun j o => ?_, apexes⟩
  obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
  change tS.R ((expSHom Δ[1] S).ev _ ((expIhom J _).ev j (coconeLegs c)))
    ((expSHom Δ[1] S).ev _ ((expIhom J _).ev j (coconeLegs c')))
  have leg := cocone_leg g c j
  have leg' := cocone_leg g c' j
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [leg.1, leg'.1]
    exact tS.refl _
  · rw [leg.2, leg'.2]
    exact apexes

/-- In a thin simplicial set, a cocone whose apex is related to the apexes of all cocones is a
colimit. -/
theorem isColimitCocone_of_thin (tS : Thin S) (c : (coconeSpace g) _⦋0⦌)
    (least : ∀ c' : (coconeSpace g) _⦋0⦌, tS.R (coconeApex c) (coconeApex c')) :
    IsColimitCocone c :=
  isHomInitial_of_thin (thinCocone g tS) c
    fun c' => thinCocone_rel g tS c c' (least c')

variable (tS : Thin S) (b : S _⦋0⦌) (above : ∀ j : J _⦋0⦌, tS.R (g.app _ j) b)

/-- The edges `g j ⟶ b`, assembled into a map from `J` to the edges of `S`. -/
def legsMap : J ⟶ sHom Δ[1] S :=
  ((expSHom Δ[1] S).thin tS).lift
    (fun j => (expSHom Δ[1] S).vert (edgeMap tS (above j)))
    fun s o => by
      obtain ⟨a, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective o
      iterate 2 rw [ExpData.ev_vert]
      obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      · rw [edgeMap_zero, edgeMap_zero]
        exact tS.rel_app g s
      · rw [edgeMap_one, edgeMap_one]
        exact tS.refl b

theorem legsMap_ev (j : J _⦋0⦌) (a : Fin 2) :
    (expSHom Δ[1] S).ev (stdSimplex.obj₀Equiv.symm a)
        ((expIhom J _).ev j ((expIhom J _).vert (legsMap g tS b above))) =
      if a = 0 then g.app _ j else b := by
  rw [ExpData.ev_vert, legsMap]
  erw [Thin.lift_app]
  rw [ExpData.ev_vert]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  · rw [edgeMap_zero]
    rfl
  · rw [edgeMap_one]
    rfl

theorem mkCocone_cond :
    (lift ((ihom J).map (S.evVertex 0)) ((ihom J).map (S.evVertex 1))).app _
        ((expIhom J _).vert (legsMap g tS b above)) =
      (lift (const (diagramVertex (g ≫ S.toEHomStdSimplexZero)))
        (curry (snd J S ≫ S.toEHomStdSimplexZero))).app _ b := by
  have diagram : diagramVertex (g ≫ S.toEHomStdSimplexZero) =
      (expIhom J (sHom Δ[0] S)).vert (g ≫ S.toEHomStdSimplexZero) := rfl
  have starts : ((ihom J).map (S.evVertex 0)).app _
        ((expIhom J _).vert (legsMap g tS b above)) =
      (const (diagramVertex (g ≫ S.toEHomStdSimplexZero))).app _ b := by
    refine (expIhom J _).ext₀ ((expSHom Δ[0] S).thin tS).sep fun j =>
      (expSHom Δ[0] S).ext₀ tS.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, legsMap_ev, const_app_zero, diagram,
      ExpData.ev_vert, comp_app_apply,
      evS_toE]
    rfl
  have stops : ((ihom J).map (S.evVertex 1)).app _
        ((expIhom J _).vert (legsMap g tS b above)) =
      ((expIhom J (sHom Δ[0] S)).Φ.symm (snd J S ≫ S.toEHomStdSimplexZero)).app _ b := by
    refine (expIhom J _).ext₀ ((expSHom Δ[0] S).thin tS).sep fun j =>
      (expSHom Δ[0] S).ext₀ tS.sep fun o => ?_
    rw [eq_pt o, expIhom_ev_map, evS_evVertex, legsMap_ev,
      ExpData.ev_symm_app, comp_app_apply, evS_toE]
    rfl
  refine Prod.ext ?_ ?_
  exacts [starts, stops]

/-- The cocone with apex `b` on a diagram in a thin simplicial set that is bounded above by `b`. -/
def mkCocone : (coconeSpace g) _⦋0⦌ :=
  pullbackVertex ((expIhom J _).vert (legsMap g tS b above)) b
    (mkCocone_cond g tS b above)

theorem coconeApex_mkCocone : coconeApex (mkCocone g tS b above) = b :=
  pullbackVertex_snd _ _ (mkCocone_cond g tS b above)

end Cocone

theorem vtx_yonedaEquiv {K : SSet.{u}} {d : ℕ} (m : Δ[d] ⟶ K) (j : Fin (d + 1)) :
    vtx (yonedaEquiv m) j = m.app _ (stdSimplex.obj₀Equiv.symm j) := by
  rewrite [← yonedaEquiv_symm_app_vtx]
  rw [Equiv.symm_apply_apply]

/-- The source `δ 1` of an edge is its vertex `0`. -/
theorem δ_one_eq_vtx {K : SSet.{u}} (s : K _⦋1⦌) :
    K.δ 1 s = vtx s 0 := by
  change K.map (SimplexCategory.δ 1).op s = _
  rw [SimplexCategory.δ_one_eq_const]
  rfl

/-- The target `δ 0` of an edge is its vertex `1`. -/
theorem δ_zero_eq_vtx {K : SSet.{u}} (s : K _⦋1⦌) :
    K.δ 0 s = vtx s 1 := by
  change K.map (SimplexCategory.δ 0).op s = _
  rw [SimplexCategory.δ_zero_eq_const]
  rfl

/-- In a thin simplicial set, every value of a diagram is related to the apex of any cocone
on it. -/
theorem rel_coconeApex {J S : SSet.{u}} {g : J ⟶ S} (tS : Thin S)
    (c : (coconeSpace g) _⦋0⦌) (j : J _⦋0⦌) :
    tS.R (g.app _ j) (coconeApex c) := by
  obtain ⟨starts, stops⟩ := cocone_leg g c j
  have along := (expSHom Δ[1] S).rel_ev tS ((expIhom J _).ev j (coconeLegs c))
    (yonedaEquiv (𝟙 Δ[1]))
  rw [vtx_yonedaEquiv, vtx_yonedaEquiv] at along
  erw [starts, stops] at along
  exact along

/-- The edge `c ⟶ c'` of the cocone space, for cocones in a thin simplicial set whose apexes are
related. -/
def coconeEdge {J S : SSet.{u}} {g : J ⟶ S} (tS : Thin S)
    (c c' : (coconeSpace g) _⦋0⦌) (apexes : tS.R (coconeApex c) (coconeApex c')) :
    (coconeSpace g) _⦋1⦌ :=
  yonedaEquiv (edgeMap (thinCocone g tS) (thinCocone_rel g tS c c' apexes))

theorem coconeEdge_src {J S : SSet.{u}} {g : J ⟶ S} (tS : Thin S)
    (c c' : (coconeSpace g) _⦋0⦌) (apexes : tS.R (coconeApex c) (coconeApex c')) :
    (coconeSpace g).δ 1 (coconeEdge tS c c' apexes) = c := by
  unfold coconeEdge
  rw [δ_one_eq_vtx, vtx_yonedaEquiv, edgeMap_zero]

theorem coconeEdge_tgt {J S : SSet.{u}} {g : J ⟶ S} (tS : Thin S)
    (c c' : (coconeSpace g) _⦋0⦌) (apexes : tS.R (coconeApex c) (coconeApex c')) :
    (coconeSpace g).δ 0 (coconeEdge tS c c' apexes) = c' := by
  unfold coconeEdge
  rw [δ_zero_eq_vtx, vtx_yonedaEquiv, edgeMap_one]

end ThinSSet

namespace Aux

theorem pullback_cond_elt {K L M : SSet.{u}} {m : K ⟶ M} {m' : L ⟶ M}
    {d : SimplexCategoryᵒᵖ} (s : (pullback m m').obj d) :
    m.app _ ((pullback.fst m m').app _ s) = m'.app _ ((pullback.snd m m').app _ s) :=
  ThinSSet.pullback_cond_app m m' s

theorem isCocartesianEdge_id' {K : SSet.{u}} (s : K _⦋1⦌) :
    IsCocartesianEdge (𝟙 K) s :=
  fun _ _ bottom _ sq =>
    ⟨⟨⟨bottom, by rw [← sq.w, Category.comp_id], Category.comp_id _⟩⟩⟩

theorem mem_largestWith_zero {K : SSet.{u}} {R : K _⦋0⦌ → Prop}
    {v : K _⦋0⦌} (hv : R v) :
    v ∈ (Subcomplex.largestWith K 0 R).obj (op ⦋0⦌) := by
  -- The subcomplex generated by `v` has no vertex other than `v`.
  have below : Subcomplex.ofSimplex v ≤ Subcomplex.largestWith K 0 R := by
    refine le_sSup fun w hw => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hw
    obtain ⟨r, rfl⟩ := hw
    obtain rfl : r = 𝟙 _ := Subsingleton.elim _ _
    simp only [Functor.map_id_apply, op_id]
    exact hv
  exact below _ (Subcomplex.mem_ofSimplex_obj v)

/-- The vertex of `Fun_M(K, L)` given by a map `G : K ⟶ L` over `M`. -/
def vertexOfHom {K M L : SSet.{u}} {f : K ⟶ M} {q : L ⟶ M}
    (G : K ⟶ L) (over : G ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift (curry (fst K Δ[0] ≫ G)) (𝟙 _) (by
    rw [Category.id_comp,
      ← yonedaEquiv_symm_zero (SSet.yonedaEquiv _),
      Equiv.symm_apply_apply, ← curry_natural_right,
      Category.assoc, over]))

theorem toHom_vertexOfHom {K M L : SSet.{u}} {f : K ⟶ M} {q : L ⟶ M}
    (G : K ⟶ L) (over : G ≫ q = f) :
    relativeFunctorSpace.toHom (vertexOfHom G over) = G := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOfHom]
  rw [← yonedaEquiv_comp, Equiv.symm_apply_apply, pullback.lift_fst]
  rw [uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- A simplex all of whose edges satisfy `R` lies in `largestWith K 1 R`. -/
theorem mem_largestWith {K : SSet.{u}} {R : K _⦋1⦌ → Prop} {d : ℕ}
    {s : K _⦋d⦌} (edges : ∀ r : ⦋1⦌ ⟶ ⦋d⦌, R (K.map r.op s)) :
    s ∈ (Subcomplex.largestWith K 1 R).obj (op ⦋d⦌) := by
  -- Simplices of this kind are closed under the simplicial operators.
  let B : K.Subcomplex :=
    { obj := fun U => {t | ∀ e : ⦋1⦌ ⟶ U.unop, R (K.map e.op t)}
      map := fun {U V} r t ht e => by
        have composite := ht (e ≫ r.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at composite }
  have good : B ∈ Set.ofPred fun B' : K.Subcomplex => ∀ t ∈ B'.obj (op ⦋1⦌), R t :=
    fun t ht => by simpa using ht (𝟙 _)
  have below : B ≤ Subcomplex.largestWith K 1 R := le_sSup good
  exact below (op ⦋d⦌) edges

/-- Every edge of `largestWith K 1 R` satisfies `R`. -/
theorem of_mem_largestWith {K : SSet.{u}} {R : K _⦋1⦌ → Prop} {s : K _⦋1⦌}
    (inside : s ∈ (Subcomplex.largestWith K 1 R).obj (op ⦋1⦌)) : R s := by
  simp only [Subcomplex.largestWith] at inside
  obtain ⟨U, ⟨B, good, rfl⟩, sB⟩ := by simpa using inside
  exact good s sB

end Aux

namespace Model

open NerveLift ThinSSet Aux

/-- The pushforward of a tuple of naturals along a based map: the entry at `y` is the maximum of
the entries lying over `y`, and `0` if there are none. -/
def push {S T : FinPointed} (φ : S ⟶ T) (t : Fin S → ℕ)
    (y : Fin T) : ℕ :=
  Finset.univ.sup fun x : Fin S => if φ.hom.toFun (some x) = some y then t x else 0

theorem push_le_iff {S T : FinPointed} (φ : S ⟶ T) (t : Fin S → ℕ)
    (y : Fin T) (b : ℕ) :
    push φ t y ≤ b ↔
      ∀ x, φ.hom.toFun (some x) = some y → t x ≤ b := by
  rw [push, Finset.sup_le_iff]
  refine ⟨fun H x hx => ?_, fun H x _ => ?_⟩
  · simpa only [if_pos hx] using H x (Finset.mem_univ x)
  · split_ifs with hx
    · exact H x hx
    · exact Nat.zero_le b

theorem le_push {S T : FinPointed} (φ : S ⟶ T) (t : Fin S → ℕ)
    {x : Fin S} {y : Fin T} (over : φ.hom.toFun (some x) = some y) :
    t x ≤ push φ t y :=
  (push_le_iff φ t y (push φ t y)).mp le_rfl x over

theorem push_id (S : FinPointed) (t : Fin S → ℕ) :
    push (𝟙 S) t = t := by
  funext y
  refine le_antisymm ((push_le_iff _ _ _ _).2 fun x hx => ?_) ?_
  · have same : x = y := Option.some_injective _ hx
    exact le_of_eq (congrArg t same)
  · exact le_push (𝟙 S) t rfl

theorem push_comp {S T U : FinPointed} (φ : S ⟶ T) (ψ : T ⟶ U)
    (t : Fin S → ℕ) :
    push (φ ≫ ψ) t = push ψ (push φ t) := by
  funext z
  have base : ψ.hom.toFun none = none := ψ.hom.map_point
  refine le_antisymm ((push_le_iff _ _ _ _).2 fun x hx => ?_)
    ((push_le_iff _ _ _ _).2 fun y hy => (push_le_iff _ _ _ _).2 fun x hx => ?_)
  · change ψ.hom.toFun (φ.hom.toFun (some x)) = some z at hx
    cases mid : φ.hom.toFun (some x) with
    | none =>
      rw [mid, base] at hx
      exact absurd hx (by simp)
    | some y =>
      rw [mid] at hx
      exact le_trans (le_push φ t mid) (le_push ψ _ hx)
  · refine le_push (φ ≫ ψ) t ?_
    change ψ.hom.toFun (φ.hom.toFun (some x)) = some z
    rw [hx, hy]

theorem push_mono {S T : FinPointed} (φ : S ⟶ T) {t t' : Fin S → ℕ}
    (below : t ≤ t') : push φ t ≤ push φ t' :=
  fun y => (push_le_iff φ t y _).mpr fun x hx =>
    le_trans (below x) (le_push φ t' hx)

theorem push_const_le {S T : FinPointed} (φ : S ⟶ T) {m m' : ℕ}
    (hm : m ≤ m') : push φ (fun _ => m) ≤ fun _ => m' :=
  fun y => (push_le_iff φ (fun _ => m) y m').mpr fun _ _ => hm

theorem push_const_eq {S T : FinPointed} (φ : S ⟶ T) (m : ℕ)
    (onto : ∀ y : Fin T, ∃ x, φ.hom.toFun (some x) = some y) :
    push φ (fun _ => m) = fun _ => m := by
  funext y
  obtain ⟨x, hx⟩ := onto y
  exact le_antisymm (push_const_le φ (le_refl m) y) (le_push φ (fun _ => m) hx)

/-- The total category `∫ F`: an object is a finite pointed set `⟨n⟩` together with a point of
`ℕⁿ`. -/
structure Tot : Type where
  /-- The finite pointed set below the object. -/
  X : FinPointed
  /-- The natural numbers attached to its non-base points. -/
  a : Fin X → ℕ

instance : Category.{0} Tot where
  Hom s t := {φ : s.X ⟶ t.X // push φ s.a ≤ t.a}
  id s := ⟨𝟙 _, by rw [push_id]⟩
  comp u v := ⟨u.1 ≫ v.1, by rw [push_comp]; exact le_trans (push_mono v.1 u.2) v.2⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

theorem Tot.comp_val {r s t : Tot} (u : r ⟶ s) (v : s ⟶ t) :
    (u ≫ v).1 = u.1 ≫ v.1 := rfl

theorem Tot.id_val (t : Tot) :
    (𝟙 t : t ⟶ t).1 = 𝟙 t.X := rfl

/-- The projection `∫ F ⟶ Fin∗` forgetting the tuple. -/
def π : Tot ⥤ FinPointed where
  obj t := t.X
  map u := u.1

theorem eqToHom_val {s t : Tot} (e : s = t) :
    (eqToHom e).1 = eqToHom (congrArg Tot.X e) := by
  subst e
  rfl

/-- The simplicial set `C^⊗`, the nerve of `∫ F`. -/
abbrev C : SSet.{0} := nerve Tot

/-- The simplicial set `O^⊗`, the nerve of `Fin∗`. -/
abbrev O : SSet.{0} :=
  finPointedNerve.{0}

/-- The structure map `p : C^⊗ ⟶ N(Fin∗)`, induced by `π`. -/
abbrev p : C ⟶ O :=
  nerveMap π ≫ up (nerve FinPointed)

/-- If the target tuple is exactly the pushforward `u_! a` of the source tuple, then `u` is
strongly coCartesian. -/
theorem isStrongCocart_of_eq {s t : Tot} (u : s ⟶ t)
    (pushes : push u.1 s.a = t.a) :
    IsStrongCocart π u := by
  intro r v w hw
  change t.X ⟶ r.X at w
  have tri : u.1 ≫ w = v.1 := hw
  have bound : push w t.a ≤ r.a := by
    have hv := v.2
    rw [← tri, push_comp, pushes] at hv
    exact hv
  exact ⟨⟨w, bound⟩, ⟨Subtype.ext tri, rfl⟩, fun k hk => Subtype.ext hk.2⟩

theorem isCocartesianEdge_of_eq (E : C _⦋1⦌)
    (pushes : push (E.map' 0 1).1 (E.obj 0).a = (E.obj 1).a) :
    IsCocartesianEdge p E := by
  obtain ⟨s, t, u, rfl⟩ := ComposableArrows.mk₁_surjective E
  have strong : IsStrongCocart π u := isStrongCocart_of_eq u pushes
  exact isCocartesianEdge_comp_up _ _ (isCocartesianEdge_nerveMap _ _ strong)

/-- Two simplices of `N(∫ F)` agree once their objects agree and they have the same image in
`N(Fin∗)`. -/
theorem tot_ext {d : ℕ} {A B : ComposableArrows Tot d}
    (objs : ∀ i, A.obj i = B.obj i) (below : A ⋙ π = B ⋙ π) :
    A = B := by
  refine CategoryTheory.Functor.ext objs fun i j e => Subtype.ext ?_
  have he := Functor.congr_hom below e
  simp only [Functor.comp_map, eqToHom_map] at he
  rw [Tot.comp_val, Tot.comp_val]
  rw [eqToHom_val, eqToHom_val]
  exact he

/-- Given a simplex `B` of `N(Fin∗)` and a monotone labelling `c` of its vertices, the simplex of
`N(∫ F)` above `B` whose `i`-th tuple is constant with value `c i`. -/
def labelSimplex {d : ℕ} (B : ComposableArrows FinPointed d)
    (c : Fin (d + 1) → ℕ) (hc : Monotone c) :
    ComposableArrows Tot d where
  obj i := ⟨B.obj i, fun _ => c i⟩
  map {i j} e := ⟨B.map e, push_const_le _ (hc (leOfHom e))⟩
  map_id i := Subtype.ext (B.map_id i)
  map_comp e e' := Subtype.ext (B.map_comp e e')

theorem labelSimplex_π {d : ℕ} (B : ComposableArrows FinPointed d)
    (c : Fin (d + 1) → ℕ) (hc : Monotone c) :
    labelSimplex B c hc ⋙ π = B := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ?_
  simp
  rfl

theorem tot_mk_congr {S S' : FinPointed} (e : S = S')
    {m m' : ℕ} (e' : m = m') :
    (⟨S, fun _ => m⟩ : Tot) = ⟨S', fun _ => m'⟩ := by
  subst e
  subst e'
  rfl

theorem labelSimplex_congr {d : ℕ} (B : ComposableArrows FinPointed d)
    {c c' : Fin (d + 1) → ℕ} {hc : Monotone c} {hc' : Monotone c'}
    (e : c = c') :
    labelSimplex B c hc = labelSimplex B c' hc' := by
  subst e
  rfl

variable {K : SSet.{0}}

theorem label_mono (wt : K _⦋0⦌ → ℕ)
    (incr : ∀ s : K _⦋1⦌, wt (vtx s 0) ≤ wt (vtx s 1))
    {d : ℕ} (x : K _⦋d⦌) :
    Monotone fun i : Fin (d + 1) => wt (vtx x i) := by
  intro i j hij
  have along := incr (K.map (SimplexCategory.mkOfLe i j hij).op x)
  rw [vtx_map, vtx_map] at along
  exact along

/-- A labelling `wt` of the vertices of `K` that increases along edges lifts `q : K ⟶ N(Fin∗)` to
a map `K ⟶ N(∫ F)`, whose tuples are constant with the values prescribed by `wt`. -/
def liftLabel (q : K ⟶ O) (wt : K _⦋0⦌ → ℕ)
    (incr : ∀ s : K _⦋1⦌, wt (vtx s 0) ≤ wt (vtx s 1)) :
    K ⟶ C where
  app U := ↾fun x =>
    labelSimplex (q.app _ x).down (fun i => wt (vtx (d := U.unop.len) x i))
      (label_mono wt incr x)
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ ⟨r⟩
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    have nat := NatTrans.naturality_apply q r.op s
    refine tot_ext (fun i => ?_) ?_
    · exact tot_mk_congr (congrArg (fun y => y.down.obj i) nat) (congrArg wt (vtx_map r s i))
    · exact (labelSimplex_π _ _ (label_mono wt incr _)).trans ((congrArg ULift.down nat).trans
        (congrArg (fun B : ComposableArrows FinPointed m => (nerve FinPointed).map r.op B)
          (labelSimplex_π _ _ (label_mono wt incr s))).symm)

theorem liftLabel_app {q : K ⟶ O} {wt : K _⦋0⦌ → ℕ}
    {incr : ∀ s : K _⦋1⦌, wt (vtx s 0) ≤ wt (vtx s 1)}
    {d : ℕ} (x : K _⦋d⦌) :
    (liftLabel q wt incr).app _ x =
      labelSimplex (q.app _ x).down (fun i => wt (vtx x i))
        (label_mono wt incr x) := rfl

theorem liftLabel_p (q : K ⟶ O) (wt : K _⦋0⦌ → ℕ)
    (incr : ∀ s : K _⦋1⦌, wt (vtx s 0) ≤ wt (vtx s 1)) :
    liftLabel q wt incr ≫ p = q := by
  ext ⟨⟨d⟩⟩ x
  exact congrArg ULift.up (labelSimplex_π _ _ (label_mono wt incr x))

theorem comp_liftLabel {L : SSet.{0}} (r : L ⟶ K) (q : K ⟶ O)
    (wt : K _⦋0⦌ → ℕ)
    (incr : ∀ s : K _⦋1⦌, wt (vtx s 0) ≤ wt (vtx s 1)) :
    r ≫ liftLabel q wt incr =
      liftLabel (r ≫ q) (fun v => wt (r.app _ v)) (fun s => by
        simpa only [vtx_app] using incr (r.app _ s)) := by
  ext ⟨⟨d⟩⟩ x
  exact @labelSimplex_congr _ _ _ _ (label_mono wt incr _)
    (label_mono (fun v => wt (r.app _ v))
      (fun s => by simpa only [vtx_app] using incr (r.app _ s)) x)
    (funext fun i => (congrArg wt (vtx_app r x i)).symm)

theorem liftLabel_congr {q q' : K ⟶ O} (e : q = q')
    (wt : K _⦋0⦌ → ℕ)
    (incr : ∀ s : K _⦋1⦌, wt (vtx s 0) ≤ wt (vtx s 1)) :
    liftLabel q wt incr = liftLabel q' wt incr := by
  subst e
  rfl

theorem liftLabel_congr' (q : K ⟶ O) {wt wt' : K _⦋0⦌ → ℕ}
    (e : wt = wt')
    (incr : ∀ s : K _⦋1⦌, wt (vtx s 0) ≤ wt (vtx s 1))
    (incr' : ∀ s : K _⦋1⦌, wt' (vtx s 0) ≤ wt' (vtx s 1)) :
    liftLabel q wt incr = liftLabel q wt' incr' := by
  subst e
  rfl

/-- A map into `N(∫ F)` is known from its values on vertices and its composite to `N(Fin∗)`. -/
theorem hom_ext_C {r r' : K ⟶ C} (below : r ≫ p = r' ≫ p)
    (verts : ∀ v : K _⦋0⦌, r.app _ v = r'.app _ v) :
    r = r' := by
  ext ⟨⟨d⟩⟩ x
  refine tot_ext (fun i => ?_) ?_
  · have at_i := congrArg (fun y : C _⦋0⦌ => y.obj 0) (verts (vtx x i))
    rw [vtx_app, vtx_app] at at_i
    exact at_i
  · exact congrArg ULift.down (congrFun (congrArg (fun f => f.app (op ⦋d⦌)) below) x)

/-- The vertex `⟨1⟩` of `N(Fin∗)`, the single colour. -/
abbrev Y1 : O _⦋0⦌ :=
  finStarVertex 1

/-- The fibre `C_⟨1⟩` of `p` over the colour. -/
abbrev F1 : SSet.{0} := fiber p Y1

/-- The maximum of the entries of the tuple of `x`. -/
def tval (x : Tot) : ℕ :=
  Finset.univ.sup x.a

theorem tval_const_le (S : FinPointed) (m : ℕ) : tval ⟨S, fun _ => m⟩ ≤ m := by
  unfold tval
  exact Finset.sup_le fun _ _ => le_refl m

theorem tval_const_one {S : FinPointed} (single : S = FinPointed.of 1)
    (m : ℕ) : tval ⟨S, fun _ => m⟩ = m := by
  subst single
  refine le_antisymm (tval_const_le _ m) ?_
  exact Finset.le_sup (f := fun _ : Fin 1 => m) (Finset.mem_univ 0)

theorem tot_eq_one (x : Tot) (single : x.X = FinPointed.of 1) :
    x = ⟨FinPointed.of 1, fun _ => tval x⟩ := by
  obtain ⟨S, b⟩ := x
  subst single
  congr 1
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact (le_antisymm (Finset.sup_le fun j _ => by rw [Subsingleton.elim j 0])
    (Finset.le_sup (f := b) (Finset.mem_univ 0))).symm

/-- The natural number carried by a vertex of the fibre `C_⟨1⟩`. -/
def fval (v : F1 _⦋0⦌) : ℕ :=
  tval (((pullback.fst p (const (X := Δ[0]) Y1)).app _ v).obj 0)

theorem fib_X (v : F1 _⦋0⦌) :
    (((pullback.fst p (const (X := Δ[0]) Y1)).app _ v).obj 0).X =
      FinPointed.of 1 := by
  have square := pullback_cond_app p (const (X := Δ[0]) Y1) v
  rw [const_app_zero] at square
  exact congrArg (fun y : O _⦋0⦌ => y.down.obj 0) square

theorem fib_obj (v : F1 _⦋0⦌) :
    ((pullback.fst p (const (X := Δ[0]) Y1)).app _ v).obj 0 =
      ⟨FinPointed.of 1, fun _ => fval v⟩ :=
  tot_eq_one _ (fib_X v)

theorem tval_le_of_hom {s t : Tot} (u : s ⟶ t) (e : s.X = t.X)
    (hu : u.1 = eqToHom e) :
    tval s ≤ tval t := by
  obtain ⟨S, b⟩ := s
  obtain ⟨T, c⟩ := t
  change S = T at e
  subst e
  have entries := u.2
  rw [hu, eqToHom_refl, push_id] at entries
  exact Finset.sup_mono_fun fun i _ => entries i

/-- Thinness of the fibre `C_⟨1⟩`: it is governed by the order `≤` on the values in `ℕ` of its
vertices. -/
def TF : Thin F1 where
  R v w := fval v ≤ fval w
  sep A r r' agree := by
    refine pullback.hom_ext (hom_ext_C ?_ fun v => ?_) ?_
    · rw [Category.assoc, Category.assoc, pullback.condition]
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [comp_app_apply, comp_app_apply, agree]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rel s := by
    let E := (pullback.fst p (const (X := Δ[0]) Y1)).app _ s
    have square := pullback_cond_app p (const (X := Δ[0]) Y1) s
    have base : E ⋙ π = ((const (X := Δ[0]) Y1).app _
        ((pullback.snd p (const (X := Δ[0]) Y1)).app _ s)).down := congrArg ULift.down square
    have arrow := CategoryTheory.Functor.congr_hom base (homOfLE (Fin.zero_le (1 : Fin 2)))
    change fval (vtx s 0) ≤ fval (vtx s 1)
    rw [fval, fval, vtx_app, vtx_app]
    refine tval_le_of_hom (E.map (homOfLE (Fin.zero_le (1 : Fin 2))))
      ((Functor.congr_obj base 0).trans (Functor.congr_obj base 1).symm) ?_
    refine arrow.trans ?_
    first
      | exact eqToHom_trans _ _
      | exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans
          (eqToHom_trans _ _)
  trans := le_trans
  lift {A} w hw :=
    pullback.lift
      (liftLabel (stdSimplex.isTerminalObj₀.from A ≫ const Y1)
        (fun v => fval (w v)) hw)
      (stdSimplex.isTerminalObj₀.from A)
      (by rw [liftLabel_p])
  lift_app {A} w hw v := pullback_ext' (by
      rewrite [← comp_app_apply, pullback.lift_fst]
      refine ComposableArrows.ext₀ ((tot_mk_congr
        (by rw [comp_app_apply, const_app_zero]; rfl)
        (by beta_reduce; rw [vtx_zero])).trans (fib_obj (w v)).symm))
    ((eq_pt _).trans (eq_pt _).symm)

/-- The vertex of `C_⟨1⟩` with value `m`; the generator `C` is the case `m = 1`. -/
def gen (m : ℕ) : F1 _⦋0⦌ :=
  pullbackVertex
    (ComposableArrows.mk₀ (⟨FinPointed.of 1, fun _ => m⟩ : Tot) : C _⦋0⦌) pt
    (by
      rw [const_app_zero]
      exact congrArg ULift.up (ComposableArrows.ext₀ rfl))

theorem fval_gen (m : ℕ) : fval (gen m) = m := by
  unfold fval gen
  erw [pullbackVertex_fst]
  exact tval_const_one rfl m

end Model

namespace Chiral

open Model ThinSSet Aux Topology

/-- The Euclidean space `ℝᵈ` of dimension `d`. -/
local notation "𝔼" d:max => EuclideanSpace ℝ (Fin d)

variable {k : ℕ}
variable {M : Type} [TopologicalSpace M]

/-- How many disks a disk union has: a choice of `n` for which `U ≃ₜ Fin n × ℝᵏ`. -/
def ncomp (U : DisjointDisks k M) : ℕ :=
  U.2.2.choose

/-- A choice of homeomorphism from a disk union `U` to `Fin n × ℝᵏ`, with `n = ncomp U`. -/
def chart (U : DisjointDisks k M) :
    U.1 ≃ₜ Fin (ncomp U) × 𝔼 k :=
  U.2.2.choose_spec.some

/-- The parametrisation `ℝᵏ ↪ U ⊆ M` of the disk of `U` with index `j`. -/
def diskEmb (U : DisjointDisks k M) (j : Fin (ncomp U))
    (y : 𝔼 k) : M :=
  ((chart U).symm (j, y)).1

theorem isOpenEmbedding_diskEmb (U : DisjointDisks k M)
    (j : Fin (ncomp U)) : IsOpenEmbedding (diskEmb U j) := by
  have image : Set.range (fun y : 𝔼 k => (j, y)) =
      ({j} : Set (Fin (ncomp U))) ×ˢ Set.univ := by
    ext ⟨i, v⟩
    simp [eq_comm]
  have isOpen_image : IsOpen (Set.range (fun y : 𝔼 k => (j, y))) := by
    rw [image]
    exact (isOpen_discrete _).prod isOpen_univ
  have slice : IsOpenEmbedding fun y : 𝔼 k => (j, y) :=
    ⟨isEmbedding_prodMkRight j, isOpen_image⟩
  exact U.2.1.isOpenEmbedding_subtypeVal.comp ((chart U).symm.isOpenEmbedding.comp slice)

/-- The open disk in `M` that is the component of `U` with index `j`. -/
def disk (U : DisjointDisks k M) (j : Fin (ncomp U)) :
    OpenDisk k M :=
  ⟨Set.range (diskEmb U j),
    (isOpenEmbedding_diskEmb U j).isOpenMap.isOpen_range,
    ⟨(isOpenEmbedding_diskEmb U j).isEmbedding.toHomeomorph.symm⟩⟩

theorem mem_disk {U : DisjointDisks k M} {j : Fin (ncomp U)}
    {m : M} :
    m ∈ (disk U j).1 ↔
      ∃ inU : m ∈ U.1, (chart U ⟨m, inU⟩).1 = j := by
  constructor
  · rintro ⟨y, rfl⟩
    have back := congrArg Prod.fst ((chart U).apply_symm_apply (j, y))
    exact ⟨((chart U).symm (j, y)).2, back⟩
  · rintro ⟨inU, rfl⟩
    have back := congrArg Subtype.val ((chart U).symm_apply_apply ⟨m, inU⟩)
    exact ⟨(chart U ⟨m, inU⟩).2, back⟩

theorem disk_subset (U : DisjointDisks k M) (j : Fin (ncomp U)) :
    (disk U j).1 ⊆ U.1 := by
  intro m inDisk
  obtain ⟨inU, _⟩ := mem_disk.1 inDisk
  exact inU

theorem eq_of_mem_disk {U : DisjointDisks k M}
    {j l : Fin (ncomp U)} {m : M}
    (mj : m ∈ (disk U j).1)
    (ml : m ∈ (disk U l).1) : j = l := by
  obtain ⟨_, idx_j⟩ := mem_disk.1 mj
  obtain ⟨_, idx_l⟩ := mem_disk.1 ml
  exact idx_j.symm.trans idx_l

theorem mem_disk_self (U : DisjointDisks k M) (m : M)
    (inU : m ∈ U.1) :
    m ∈ (disk U (chart U ⟨m, inU⟩).1).1 :=
  mem_disk.2 ⟨inU, rfl⟩

theorem iUnion_disk (U : DisjointDisks k M) :
    ⋃ j, (disk U j).1 = U.1 := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun j => disk_subset U j) ?_
  intro m inU
  exact Set.mem_iUnion.2 ⟨_, mem_disk_self U m inU⟩

theorem pairwise_disjoint_disk (U : DisjointDisks k M) :
    Pairwise fun j l =>
      Disjoint (disk U j).1 (disk U l).1 := by
  intro j l ne
  exact Set.disjoint_left.2 fun m mj ml => ne (eq_of_mem_disk mj ml)

theorem nonempty_iff_ncomp (U : DisjointDisks k M) :
    U.1.Nonempty ↔ ncomp U ≠ 0 := by
  refine ⟨?_, fun some_disk => ?_⟩
  · rintro ⟨m, inU⟩
    have bound := (chart U ⟨m, inU⟩).1.isLt
    omega
  · have first_disk : Fin (ncomp U) := ⟨0, Nat.pos_of_ne_zero some_disk⟩
    exact ⟨diskEmb U first_disk 0, ((chart U).symm (first_disk, 0)).2⟩

/-- For `U ⊆ T`, the index of the component of `T` that contains the disk of `U` with
index `j`. -/
def idxMap {U T : DisjointDisks k M} (sub : U.1 ⊆ T.1)
    (j : Fin (ncomp U)) :
    Fin (ncomp T) :=
  (chart T
    ⟨diskEmb U j 0, sub ((chart U).symm (j, 0)).2⟩).1

theorem disk_subset_idxMap {U T : DisjointDisks k M}
    (sub : U.1 ⊆ T.1) (j : Fin (ncomp U)) :
    (disk U j).1 ⊆ (disk T (idxMap sub j)).1 := by
  rintro _ ⟨y, rfl⟩
  -- a continuous index on the connected space `ℝᵏ` cannot jump
  have cont_idx : Continuous fun z : 𝔼 k =>
      (chart T ⟨diskEmb U j z, sub ((chart U).symm (j, z)).2⟩).1 :=
    continuous_fst.comp <| (chart T).continuous.comp <|
      (isOpenEmbedding_diskEmb U j).continuous.subtype_mk _
  exact mem_disk.2 ⟨_, PreconnectedSpace.constant inferInstance cont_idx⟩

theorem idxMap_eq {U T : DisjointDisks k M} (sub : U.1 ⊆ T.1)
    (j : Fin (ncomp U)) (l : Fin (ncomp T)) {m : M}
    (mj : m ∈ (disk U j).1) (ml : m ∈ (disk T l).1) :
    idxMap sub j = l :=
  eq_of_mem_disk (disk_subset_idxMap sub j mj) ml

/-- The object `(U₁, …, Uₙ)` of `Disk(M)^⊗` formed by the components of a disk union `U`. -/
def compsObj (U : DisjointDisks k M) :
    OpenDisk.Tensor k M :=
  ⟨⟨ncomp U, disk U⟩⟩

/-- An inclusion `U ⊆ T` as a morphism of `Disk(M)^⊗`, which sends each component of `U` to the
component of `T` containing it. -/
def compsMap {U T : DisjointDisks k M} (sub : U.1 ⊆ T.1) :
    compsObj U ⟶ compsObj T :=
  ⟨fun j => some ⟨idxMap sub j, homOfLE (disk_subset_idxMap sub j)⟩,
    fun _ _ inc _ => Set.inclusion_injective (leOfHom inc),
    fun i j l inc inc' ne at_i at_j => by
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (Option.some.inj at_i)
      obtain ⟨_same, -⟩ := Sigma.mk.inj_iff.1 (Option.some.inj at_j)
      rw [Set.disjoint_left]
      rintro m ⟨y, rfl⟩ ⟨z, meet⟩
      exact ne (eq_of_mem_disk y.2 ((congrArg Subtype.val meet) ▸ z.2))⟩

theorem tensor_hom_ext {A B : OpenDisk.Tensor k M}
    {r s : A ⟶ B}
    (same : ∀ i, (r.hom i).map Sigma.fst = (s.hom i).map Sigma.fst) :
    r = s := by
  refine WideSubcategory.hom_ext _ (funext fun j => ?_)
  have at_j := same j
  rcases er : r.hom j with _ | ⟨a, v⟩ <;> rcases es : s.hom j with _ | ⟨b, w⟩ <;>
    rw [er, es] at at_j <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at at_j
  all_goals first
    | rfl
    | (subst at_j; exact congrArg some (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))

/-- Splitting a disk union into its components, as a functor `Disj(M) → Disk(M)^⊗`. -/
def compsAll (d : ℕ) (N : Type) [TopologicalSpace N] :
    DisjointDisks d N ⥤
      OpenDisk.Tensor d N where
  obj := compsObj
  map inc := compsMap (leOfHom inc)
  map_id U := tensor_hom_ext fun j => by
    change some (idxMap (leOfHom (𝟙 U)) j) = some j
    exact congrArg some (idxMap_eq _ j j (Set.mem_range_self 0) (Set.mem_range_self 0))
  map_comp {U T S} r s := tensor_hom_ext fun j => by
    change some (idxMap (leOfHom (r ≫ s)) j) = some (idxMap (leOfHom s) (idxMap (leOfHom r) j))
    exact congrArg some (idxMap_eq _ j _ (Set.mem_range_self 0) <|
      disk_subset_idxMap _ _ <| disk_subset_idxMap _ _ <| Set.mem_range_self 0)

theorem isActive_comp {A B D : FinPointed}
    {r : A ⟶ B} {s : B ⟶ D}
    (act_r : FinPointed.IsActive r) (act_s : FinPointed.IsActive s) :
    FinPointed.IsActive (r ≫ s) := by
  intro i down
  exact act_r i (act_s _ down)

theorem isActive_id (A : FinPointed) :
    FinPointed.IsActive (𝟙 A) := by
  intro i down
  exact down

theorem isActive_iso {A B : FinPointed} (w : A ≅ B) :
    FinPointed.IsActive w.hom := by
  intro i down
  have back : w.inv.hom.toFun (w.hom.hom.toFun i) = i :=
    congrArg (fun r : A ⟶ A => r.hom.toFun i) w.hom_inv_id
  rw [down, w.inv.hom.map_point] at back
  exact back.symm

theorem isActive_fold (d : ℕ) :
    FinPointed.IsActive (FinPointed.fold d) := by
  intro i down
  cases i with
  | none => rfl
  | some j => exact absurd down (by simp [FinPointed.fold, FinPointed.ofPartial])

theorem surj_comp {A B D : FinPointed}
    {r : A ⟶ B} {s : B ⟶ D}
    (onto_r : FinPointed.surjective r) (onto_s : FinPointed.surjective s) :
    FinPointed.surjective (r ≫ s) := by
  intro l
  obtain ⟨j, rfl⟩ := onto_s l
  obtain ⟨i, rfl⟩ := onto_r j
  exact ⟨i, rfl⟩

theorem surj_iso {A B : FinPointed} (w : A ≅ B) :
    FinPointed.surjective w.hom := by
  intro j
  exact ⟨w.inv.hom.toFun j, congrArg (fun r : B ⟶ B => r.hom.toFun j) w.inv_hom_id⟩

theorem nat_eq_of_iso {A B : FinPointed} (w : A ≅ B) :
    (A : ℕ) = B := by
  have cards := Fintype.card_congr (α := Option (Fin A)) (β := Option (Fin B))
    { toFun := w.hom.hom.toFun
      invFun := w.inv.hom.toFun
      left_inv := fun i => congrArg (fun r : A ⟶ A => r.hom.toFun i) w.hom_inv_id
      right_inv := fun j => congrArg (fun r : B ⟶ B => r.hom.toFun j) w.inv_hom_id }
  simpa using cards

/-- The projection to `Fin∗` of a category of disjoint images, which keeps just the index sets. -/
abbrev projD {I : Type*} [Category I]
    (R : I ⥤ Type*) :
    Amalg.DisjointImages R ⥤ FinPointed :=
  wideSubcategoryInclusion _ ⋙ Amalg.proj I

theorem projD_map_map {I B : Type*} [Category I] [Category B]
    (H : I ⥤ B) {R : I ⥤ Type*} {S : B ⥤ Type*}
    (inj : ∀ {a b : I} (r : a ⟶ b),
      Function.Injective (R.map r) → Function.Injective (S.map (H.map r)))
    (disj : ∀ {a a' b : I} (r : a ⟶ b) (r' : a' ⟶ b),
      Disjoint (Set.range (R.map r)) (Set.range (R.map r')) →
        Disjoint (Set.range (S.map (H.map r)))
          (Set.range (S.map (H.map r'))))
    {P Q : Amalg.DisjointImages R} (t : P ⟶ Q) :
    (projD S).map ((Amalg.DisjointImages.map H inj disj).map t) =
      (projD R).map t := by
  refine congrArg FinPointed.ofPartial (funext fun i => ?_)
  change Option.map _ (Option.map _ (t.hom i)) = Option.map _ (t.hom i)
  rcases t.hom i with _ | ⟨j, r⟩ <;> rfl

theorem isActive_compsMap {U T : DisjointDisks k M}
    (sub : U.1 ⊆ T.1) :
    FinPointed.IsActive
      ((projD (OpenDisk.incl k M)).map (compsMap sub)) := by
  intro i down
  cases i with
  | none => rfl
  | some j => exact absurd down (Option.some_ne_none _)

theorem surj_compsMap {U T : DisjointDisks k M}
    (sub : U.1 ⊆ T.1) (onto : IsPiZeroSurjective U.1 T.1) :
    FinPointed.surjective
      ((projD (OpenDisk.incl k M)).map (compsMap sub)) := by
  intro target
  cases target with
  | none => exact ⟨none, rfl⟩
  | some l =>
    have centre : diskEmb T l 0 ∈ T.1 := ((chart T).symm (l, 0)).2
    obtain ⟨m, inU, near⟩ := onto _ centre
    -- no connected subset of `T` through the centre leaves the disk with index `l`
    have stays : connectedComponentIn T.1 (diskEmb T l 0) ⊆ (disk T l).1 := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (disk T l).2.1
        (isOpen_biUnion fun j (_ : j ≠ l) => (disk T j).2.1) ?_ ?_
        ⟨_, mem_connectedComponentIn centre, Set.mem_range_self 0⟩
      · refine Set.disjoint_left.2 fun z here there => ?_
        obtain ⟨j, ne, zj⟩ := Set.mem_iUnion₂.1 there
        exact ne (eq_of_mem_disk zj here)
      · intro z inComp
        have inT := connectedComponentIn_subset _ _ inComp
        by_cases idx : (chart T ⟨z, inT⟩).1 = l
        · exact Or.inl (mem_disk.2 ⟨inT, idx⟩)
        · exact Or.inr (Set.mem_iUnion₂.2 ⟨_, idx, mem_disk_self T z inT⟩)
    refine ⟨some (chart U ⟨m, inU⟩).1, ?_⟩
    change some (idxMap sub _) = some l
    exact congrArg some (idxMap_eq sub _ l (mem_disk_self U m inU) (stays near))

variable {J : Type} [Category.{0} J]
variable (c : J ⥤ DisjointDisks k M)

/-- The functor to `Fin∗` sending `V` to `⟨n_V⟩`: it underlies `ψ` applied to the tuples
`(V₁, …, Vₙ)`. -/
def Φ : J ⥤ FinPointed :=
  c ⋙ compsAll k M ⋙
    OpenDisk.tensorToManifoldLittleCubes k M ⋙
      wideSubcategoryInclusion _ ⋙ Amalg.proj _

/-- The equivalence of `Disk(M)'^⊗` with `Disk(M)^⊗` that `φ^⊗` provides. -/
abbrev chartEquiv (d : ℕ) (N : Type) [TopologicalSpace N] :=
  (OpenChart.tensorToOpenDisk d N).asEquivalence

theorem Φ_map {a b : J} (r : a ⟶ b) :
    (Φ c).map r = (projD (OpenDisk.incl k M)).map
      ((chartEquiv k M).functor.map ((chartEquiv k M).inverse.map
        ((compsAll k M).map (c.map r)))) := by
  have via_charts : (Φ c).map r =
      (projD (OpenChart.toOpenDisk k M ⋙ OpenDisk.incl k M)).map
        ((OpenChart.tensorToOpenDisk k M).inv.map ((compsAll k M).map (c.map r))) := by
    unfold Φ
    unfold OpenDisk.tensorToManifoldLittleCubes
    unfold OpenChart.tensorToManifoldLittleCubes
    exact projD_map_map (OpenChart.toIsotopyCharts k M)
      (fun q _ => q.1.2.injective)
      (fun {A A' B} q q' apart => Set.disjoint_left.2 (by
        rintro _ ⟨y, rfl⟩ ⟨z, meet⟩
        refine Set.disjoint_left.1 apart
          (Set.mem_range_self (⟨A.1 y, y, rfl⟩ : Set.range A.1))
          (Set.mem_range.2 ⟨⟨A'.1 z, z, rfl⟩, Subtype.ext ?_⟩)
        exact ((DFunLike.congr_fun q'.2 z).symm.trans (congrArg B.1 meet)).trans
          (DFunLike.congr_fun q.2 y))) _
  exact via_charts.trans
    (projD_map_map (OpenChart.toOpenDisk k M) (fun _ i => i) (fun _ _ d => d) _).symm

theorem isActive_Φ {a b : J} (r : a ⟶ b) :
    FinPointed.IsActive ((Φ c).map r) := by
  rw [Φ_map, Equivalence.fun_inv_map]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  refine isActive_comp (isActive_iso ((projD _).mapIso ((chartEquiv k M).counitIso.app _))) ?_
  refine isActive_comp (isActive_compsMap _) ?_
  exact isActive_iso ((projD _).mapIso ((chartEquiv k M).counitIso.app _)).symm

theorem Φ_obj (a : J) :
    ((Φ c).obj a : ℕ) = ncomp (c.obj a) :=
  nat_eq_of_iso <| (projD (OpenDisk.incl k M)).mapIso <|
    (chartEquiv k M).counitIso.app _

theorem fold_comp {a b : J} (r : a ⟶ b) :
    (Φ c).map r ≫ FinPointed.fold ((Φ c).obj b) =
      FinPointed.fold ((Φ c).obj a) := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i => ?_))
  cases i with
  | none => rfl
  | some j =>
    change (FinPointed.fold _).hom.toFun (((Φ c).map r).hom.toFun (some j)) = some 0
    cases image : ((Φ c).map r).hom.toFun (some j) with
    | none => exact absurd (isActive_Φ c r _ image) (Option.some_ne_none _)
    | some l => rfl

/-- The functor from `J` to arrows of `Fin∗` whose value at `V` is the fold map
`⟨n_V⟩ → ⟨1⟩`. -/
def foldArrows :
    J ⥤ ComposableArrows FinPointed 1 where
  obj a := ComposableArrows.mk₁
    (FinPointed.fold ((Φ c).obj a))
  map r := ComposableArrows.homMk₁ ((Φ c).map r) (𝟙 _)
    (by exact (Category.comp_id _).trans (fold_comp c r).symm)
  map_id a := ComposableArrows.hom_ext₁ ((Φ c).map_id a) rfl
  map_comp r s :=
    ComposableArrows.hom_ext₁ ((Φ c).map_comp r s) (Category.comp_id _).symm

/-- The functor `Ψ` from `J × [1]` to `Fin∗`: on `J × {0}` it is `V ↦ ⟨n_V⟩`, and on `J × {1}` it
is constant at `⟨1⟩`. -/
def Ψ : J × Fin 2 ⥤ FinPointed :=
  Functor.uncurry.obj (foldArrows c)

theorem isActive_mk₁_map {A B : FinPointed} (r : A ⟶ B)
    (act : FinPointed.IsActive r) {i j : Fin 2} (t : i ⟶ j) :
    FinPointed.IsActive ((ComposableArrows.mk₁ r).map t) := by
  have ord := leOfHom t
  have ends : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := ends
  · rw [Subsingleton.elim t (𝟙 _), CategoryTheory.Functor.map_id]
    exact isActive_id _
  · exact act
  · rw [Subsingleton.elim t (𝟙 _), CategoryTheory.Functor.map_id]
    exact isActive_id _

theorem isActive_foldArrows_app {a b : J} (r : a ⟶ b)
    (i : Fin 2) :
    FinPointed.IsActive (((foldArrows c).map r).app i) := by
  have ends : i = 0 ∨ i = 1 := by omega
  obtain rfl | rfl := ends
  · exact isActive_Φ c r
  · exact isActive_id _

theorem isActive_Ψ {z w : J × Fin 2} (r : z ⟶ w) :
    FinPointed.IsActive ((Ψ c).map r) :=
  isActive_comp (isActive_foldArrows_app c r.1 z.2)
    (isActive_mk₁_map _ (isActive_fold _) r.2)

/-- The nerve `K = N(J)` as a simplicial set, the mapping spaces of `J` being discrete. -/
abbrev K (I : Type) [Category.{0} I] :
    SSet.{0} :=
  topCoherentNerve (LocallyDiscreteTop I)

/-- What `Ψ` induces on nerves: the map `K × Δ¹ → N(Fin∗)` used for the transport. -/
def G : K J ⊗ Δ[1] ⟶ O where
  app U := ↾fun s => ULift.up ((LocallyDiscreteTop.toNerve.app U s.1).prod'
    (stdSimplex.asOrderHom s.2).monotone.functor ⋙ Ψ c)
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ ⟨r⟩
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    have nat := NatTrans.naturality_apply (LocallyDiscreteTop.toNerve (D := J)) r.op s.1
    change ULift.up ((LocallyDiscreteTop.toNerve.app _ ((K J).map r.op s.1)).prod' _ ⋙ Ψ c) = _
    rw [nat]
    rfl

/-- The object of `J` that a vertex of `K` stands for. -/
def vJ (s : K J _⦋0⦌) : J :=
  (LocallyDiscreteTop.toNerve.app _ s).obj 0

theorem vJ_vtx {n : ℕ} (s : K J _⦋n⦌)
    (j : Fin (n + 1)) :
    vJ (vtx s j) =
      (LocallyDiscreteTop.toNerve.app _ s).obj j := by
  unfold vJ vtx
  rw [NatTrans.naturality_apply
    (LocallyDiscreteTop.toNerve (D := J))]
  rfl

open Classical in
/-- The label `1` for a vertex with nonempty disk union, and `0` for one with empty disk union. -/
def nz (s : K J _⦋0⦌) : ℕ :=
  if (c.obj (vJ s)).1.Nonempty then 1 else 0

theorem nz_mono (s : K J _⦋1⦌) :
    nz c (vtx s 0) ≤ nz c (vtx s 1) := by
  have grows : (c.obj (vJ (vtx s 0))).1 ⊆ (c.obj (vJ (vtx s 1))).1 := by
    rw [vJ_vtx, vJ_vtx]
    exact leOfHom (c.map ((LocallyDiscreteTop.toNerve.app _ s).map' 0 1))
  unfold nz
  split_ifs with full full'
  all_goals first
    | omega
    | exact absurd (full.mono grows) full'

theorem nz_le_one (s : K J _⦋0⦌) :
    nz c s ≤ 1 := by
  unfold nz
  split <;> omega

/-- The transport `θ ⇒ θ^⊗`, valued in `C^⊗ = N(∫ F)`. It lies over `Ψ`, and every label is `1`,
except at `∅`, where it is `0`. -/
def transport : K J ⊗ Δ[1] ⟶ C :=
  liftLabel (G c) (fun s => nz c s.1) (fun e => nz_mono c e.1)

/-- The map `N(J) → N(Fin∗)` sending `V` to `⟨n_V⟩`. -/
def g₀ : K J ⟶ O :=
  LocallyDiscreteTop.toNerve ≫
    nerveMap (Φ c) ≫
      NerveLift.up (nerve FinPointed)

theorem tot_eq_of {X : FinPointed} {l l' : ℕ}
    (agree : ¬ @Eq ℕ X 0 → l = l') :
    (⟨X, fun _ => l⟩ : Tot) =
      ⟨X, fun _ => l'⟩ := by
  by_cases void : @Eq ℕ X 0
  · congr 1
    funext i
    exact Fin.elim0 (Fin.cast void i)
  · rw [agree void]

theorem nz_eq_one {s : K J _⦋0⦌}
    (full : ¬ @Eq ℕ ((Φ c).obj (vJ s)) 0) :
    nz c s = 1 := by
  rw [Φ_obj] at full
  unfold nz
  exact if_pos ((nonempty_iff_ncomp _).2 full)

theorem nz_eq_zero {s : K J _⦋0⦌}
    (void : @Eq ℕ ((Φ c).obj (vJ s)) 0) :
    nz c s = 0 := by
  rw [Φ_obj] at void
  unfold nz
  exact if_neg fun full => (nonempty_iff_ncomp _).1 full void

theorem transport_zero :
    lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        transport c =
      liftLabel (g₀ c) (fun _ => 1)
        (fun _ => le_rfl) := by
  refine hom_ext_C ?_ fun v => ?_
  · rw [Category.assoc, show transport c ≫ p = G c from liftLabel_p _ _ _, liftLabel_p]
    ext ⟨⟨m⟩⟩ s
    refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ?_)
    rfl
  · have at_v : nz c (vtx ((lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 0)) :
        K J ⟶ K J ⊗ Δ[1]).app _ v) 0).1 = nz c v := by
      rw [vtx_zero] <;> rfl
    try rw [comp_app_apply]
    refine ComposableArrows.ext₀ ?_
    first
      | exact (tot_eq_of (X := (Φ c).obj (vJ v)) (l' := 1)
          fun full => at_v.trans (nz_eq_one c full) :)
      | exact tot_eq_of fun full => at_v.trans (nz_eq_one c full)

theorem diag_cond :
    (lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
        transport c) ≫ p =
      stdSimplex.isTerminalObj₀.from (K J) ≫
        const Y1 := by
  rw [Category.assoc, show transport c ≫ p = G c from liftLabel_p _ _ _]
  ext ⟨⟨m⟩⟩ s
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ?_)
  rfl

/-- The end `θ^⊗ : K → C_⟨1⟩` of the transport, with value `⊗ᵢ A(Vᵢ)` at `V`. -/
def diagram : K J ⟶ F1 :=
  pullback.lift
    (lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 1)) ≫
      transport c)
    (stdSimplex.isTerminalObj₀.from (K J))
    (diag_cond c)

theorem fval_diagram (s : K J _⦋0⦌) :
    fval ((diagram c).app _ s) = nz c s := by
  have at_s : nz c (vtx ((lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 1)) :
      K J ⟶ K J ⊗ Δ[1]).app _ s) 0).1 = nz c s := by
    rw [vtx_zero] <;> rfl
  unfold fval
  rw [← comp_app_apply,
    diagram, pullback.lift_fst]
  try rw [comp_app_apply]
  change tval ⟨FinPointed.of 1, fun _ => nz c
    (vtx ((lift (𝟙 (K J)) (const (stdSimplex.obj₀Equiv.symm 1)) :
      K J ⟶ K J ⊗ Δ[1]).app _ s) 0).1⟩ = nz c s
  rw [tval_const_one rfl, at_s]

theorem active_to_one {X Y : FinPointed} (r : X ⟶ Y)
    (act : FinPointed.IsActive r) (single : @Eq ℕ Y 1)
    (i : Fin X) (j : Fin Y) :
    r.hom.toFun (some i) = some j := by
  cases image : r.hom.toFun (some i) with
  | none => exact absurd (act _ image) (Option.some_ne_none _)
  | some l =>
    have l0 := Nat.lt_one_iff.1 (Nat.lt_of_lt_of_eq l.isLt single)
    have j0 := Nat.lt_one_iff.1 (Nat.lt_of_lt_of_eq j.isLt single)
    exact congrArg some (Fin.ext (l0.trans j0.symm))

theorem isCocartesian_transport (s : K J _⦋0⦌) :
    IsActiveOver p
        (yonedaEquiv (lift (const s) (𝟙 Δ[1]) ≫ transport c)) ∧
      IsCocartesianEdge p
        (yonedaEquiv (lift (const s) (𝟙 Δ[1]) ≫ transport c)) := by
  have ends : ∀ t : Fin 2,
      (vtx ((lift (const s) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 Δ[1]))) t).1 = s := by
    intro t
    rw [← vtx_app]
    first
      | exact const_app_zero (K := Δ[1]) s _
      | exact const_app_zero (L := Δ[1]) s _
  rw [yonedaEquiv_comp]
  refine ⟨isActive_Ψ c _, ?_⟩
  refine isCocartesianEdge_of_eq _ ?_
  change push _ (fun _ => nz c
      (vtx ((lift (const s) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 Δ[1]))) 0).1) =
    fun _ => nz c
      (vtx ((lift (const s) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 Δ[1]))) 1).1
  rw [ends 0, ends 1]
  funext j
  by_cases void : @Eq ℕ ((Φ c).obj (vJ s)) 0
  · rw [nz_eq_zero c void]
    refine le_antisymm ?_ (Nat.zero_le _)
    exact (push_le_iff _ _ _ _).2 fun _ _ => le_rfl
  · rw [nz_eq_one c void]
    refine le_antisymm ?_ ?_
    · exact (push_le_iff _ _ _ _).2 fun _ _ => le_rfl
    · obtain ⟨i⟩ : Nonempty (Fin ((Φ c).obj (vJ s))) := ⟨⟨0, Nat.pos_of_ne_zero void⟩⟩
      have foot :
          vtx ((lift (const s) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 Δ[1]))).1 0 = s := by
        first
          | exact ends 0
          | (change vtx ((const s : Δ[1] ⟶ K J).app _ (yonedaEquiv (𝟙 Δ[1]))) 0 = s
             rw [← vtx_app]
             first
               | exact const_app_zero (K := Δ[1]) s _
               | exact const_app_zero (L := Δ[1]) s _)
      have size : @Eq ℕ ((Φ c).obj (vJ s)) _ :=
        congrArg (fun a : J => ((Φ c).obj a : ℕ))
          ((congrArg vJ foot).symm.trans
            (vJ_vtx ((lift (const s) (𝟙 Δ[1])).app _ (yonedaEquiv (𝟙 Δ[1]))).1 0))
      first
        | (refine le_push _ (fun _ => 1) (i := Fin.cast size i) (j := j) ?_
           exact active_to_one _ (isActive_Ψ c _) rfl _ _)
        | (apply le_push _ (fun _ => 1)
           exact active_to_one _ (isActive_Ψ c _) rfl (Fin.cast size i) _)
        | exact le_push _ (fun _ => 1)
            (active_to_one _ (isActive_Ψ c _) rfl (Fin.cast size i) j)

open EnrichedCategory in
/-- An object `X` of a simplicial category, seen as a vertex of the simplicial nerve: it is the
constant simplicial functor at `X` on `C[Δ⁰]`. -/
def nerveVertex {E : Type*} [Category E]
    [SimplicialCategory E] (x : E) :
    SimplicialNerve E _⦋0⦌ where
  obj _ := x
  map _ _ := toUnit _ ≫ eId SSet x
  map_id _ := by
    rw [← Category.assoc, toUnit_unique (eId SSet _ ≫ toUnit _) (𝟙 _), Category.id_comp]
  map_comp _ _ _ := by
    have unit_left : eId SSet x ▷ (x ⟶[SSet] x) ≫ eComp SSet x x x = (λ_ _).hom := by
      have law := e_id_comp SSet x x
      rwa [Iso.inv_comp_eq, Category.comp_id] at law
    have idem : (eId SSet x ⊗ₘ eId SSet x) ≫ eComp SSet x x x = (λ_ _).hom ≫ eId SSet x := by
      rw [tensorHom_def', Category.assoc, unit_left, leftUnitor_naturality]
    rw [← tensorHom_comp_tensorHom, Category.assoc, idem, ← Category.assoc, ← Category.assoc]
    congr 1

/-- The colimit `∫ = colim_V ⊗ᵢ A(Vᵢ)` when `A` is the commutative algebra `1` of `(ℕ, max, 0)`.
Its value is `1`, which is already reached at any nonempty `V₀`. -/
def tensorColimit (V₀ : J)
    (full : (c.obj V₀).1.Nonempty) (t : K J ⟶ C)
    (same : t = liftLabel (g₀ c) (fun _ => 1) (fun _ => le_rfl)) :
    SSet.TensorColimit p t where
  diagram := diagram c
  transport := transport c
  transport_zero :=
    same ▸ transport_zero c
  transport_one :=
    (pullback.lift_fst _ _ _).symm
  active_cocartesian s := isCocartesian_transport c s
  cocone := mkCocone (diagram c) TF (gen 1) (fun s => by
    change fval _ ≤ fval _
    rw [fval_diagram, fval_gen]
    exact nz_le_one c s)
  isColimit := isColimitCocone_of_thin (diagram c) TF _ (fun y => by
    have reach := rel_coconeApex TF y (nerveVertex (V₀ : LocallyDiscreteTop J))
    change fval _ ≤ fval _ at reach ⊢
    rw [coconeApex_mkCocone, fval_gen]
    rw [fval_diagram] at reach
    refine le_of_eq_of_le ?_ reach
    have occupied : (c.obj (vJ (nerveVertex
        (V₀ : LocallyDiscreteTop J)))).1.Nonempty := full
    exact (if_pos occupied).symm)

/-- The whole line `ℝ¹` as an object of `Disj(ℝ¹)`, consisting of a single disk. -/
def univDisks :
    DisjointDisks 1 (𝔼 1) :=
  ⟨Set.univ, isOpen_univ, 1,
    ⟨(Homeomorph.Set.univ _).trans
      (Homeomorph.uniqueProd (Fin 1) (𝔼 1)).symm⟩⟩

theorem univDisks_nonempty : (univDisks).1.Nonempty := ⟨0, Set.mem_univ _⟩

/-- The forgetful functor `{V ∈ Disj(ℝ¹) | V ⊆ ℝ¹} → Disj(ℝ¹)`. -/
def subIncl :
    {W : DisjointDisks 1 (𝔼 1) // W.1 ⊆ Set.univ} ⥤
      DisjointDisks 1 (𝔼 1) :=
  Monotone.functor (f := Subtype.val) fun _ _ sub => sub

/-- The inclusion `Disj(ℝ¹)^nu → Disj(ℝ¹)`. -/
def nuIncl :
    DisjointDisks.Nu 1 (𝔼 1) ⥤
      DisjointDisks 1 (𝔼 1) :=
  wideSubcategoryInclusion _ ⋙
    ObjectProperty.ι _

/-- The commutative algebra `1` of `(ℕ, max, 0)`, regarded as an algebra on `E_{ℝ¹}`: its values
are the constant tuples `(1, …, 1)`. -/
def algOne :
    ManifoldLittleCubes.nerve 1 (𝔼 1) ⟶ C :=
  liftLabel
    (ManifoldLittleCubes.finProj 1 (𝔼 1))
    (fun _ => 1) (fun _ => le_rfl)

theorem theta_eq (d : J ⥤ DisjointDisks 1 (𝔼 1)) :
    discreteNerveMap (d ⋙ compsAll 1 (𝔼 1)) ≫
        OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫ algOne =
      liftLabel (g₀ d) (fun _ => 1) (fun _ => le_rfl) := by
  rw [← Category.assoc,
    algOne, comp_liftLabel]
  refine liftLabel_congr ?_ _ _
  ext ⟨⟨m⟩⟩ s
  rfl

/-- Topological chiral homology over `U = ℝ¹` of the commutative algebra `1` on `E_{ℝ¹}`, with
values in `(ℕ, max, 0)`: `∫_{ℝ¹} 1 = 1`. The chart of each `V ∈ Disj(ℝ¹)` enumerates its
components. -/
def chiralHomologyLine :
    TopologicalChiralHomology p algOne
      (Set.univ : Set (𝔼 1)) where
  components :=
    subIncl ⋙ compsAll 1 (𝔼 1)
  iUnion_components V := iUnion_disk V.1
  pairwise_disjoint V := pairwise_disjoint_disk V.1
  toTensorColimit :=
    tensorColimit subIncl ⟨univDisks, Set.subset_univ _⟩
      univDisks_nonempty _ (theta_eq subIncl)

/-- The colimit in `(ℕ, max, 0)` that `chiralHomologyLine` carries:
`colim_{V ⊆ ℝ¹} ⊗ᵢ 1 = 1`. -/
def tensorColimitLine :
    SSet.TensorColimit p
      (discreteNerveMap
          (subIncl ⋙ compsAll 1 (𝔼 1)) ≫
        OpenDisk.tensorToManifoldLittleCubesNerve 1 (𝔼 1) ≫
          algOne) :=
  chiralHomologyLine.toTensorColimit

theorem surj_Φ_nu {A B : DisjointDisks.Nu 1 (𝔼 1)}
    (r : A ⟶ B) :
    FinPointed.surjective
      ((Φ nuIncl).map r) := by
  rw [Φ_map, Equivalence.fun_inv_map]
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  refine surj_comp (surj_iso ((projD _).mapIso ((chartEquiv 1 (𝔼 1)).counitIso.app _))) ?_
  refine surj_comp (surj_compsMap _ r.2) ?_
  exact surj_iso ((projD _).mapIso ((chartEquiv 1 (𝔼 1)).counitIso.app _)).symm

theorem range_le_nonunital :
    Subcomplex.range
        (discreteNerveMap (nuIncl ⋙ compsAll 1 (𝔼 1)) ≫
          OpenDisk.tensorToManifoldLittleCubesNerve
            1 (𝔼 1)) ≤
      nonunitalSuboperad
        (ManifoldLittleCubes.finProj 1 (𝔼 1)) := by
  rintro ⟨⟨m⟩⟩ _ ⟨s, rfl⟩
  refine mem_largestWith fun e => ?_
  rw [← NatTrans.naturality_apply]
  exact surj_Φ_nu
    ((LocallyDiscreteTop.toNerve.app _
      ((K (DisjointDisks.Nu 1 (𝔼 1))).map e.op s)).map' 0 1)

/-- The restriction of the algebra `1` to the nonunital part `(E_{ℝ¹}^⊗)_nu`. -/
def algOneNu :
    (nonunitalSuboperad
      (ManifoldLittleCubes.finProj 1 (𝔼 1)) : SSet.{0}) ⟶ C :=
  liftLabel
    ((nonunitalSuboperad _).ι ≫ ManifoldLittleCubes.finProj 1 (𝔼 1))
    (fun _ => 1) (fun _ => le_rfl)

/-- Factorization homology of the nonunital algebra `1` of `(ℕ, max, 0)` over the line, that is
`colim_{Disj(ℝ¹)^nu} ⊗ᵢ 1`; again `∫_{ℝ¹} 1 = 1`. -/
def factorizationHomologyLine :
    FactorizationHomology 1 (𝔼 1) p algOneNu where
  components :=
    nuIncl ⋙ compsAll 1 (𝔼 1)
  iUnion_components V := iUnion_disk V.obj.obj
  pairwise_disjoint V := pairwise_disjoint_disk V.obj.obj
  lift :=
    Subcomplex.lift _ range_le_nonunital
  lift_ι := Subcomplex.lift_ι _ _
  toTensorColimit :=
    tensorColimit nuIncl ⟨⟨univDisks, univDisks_nonempty⟩⟩
      univDisks_nonempty _ (by
        rw [algOneNu, comp_liftLabel]
        refine liftLabel_congr ?_ _ _
        rw [← Category.assoc,
          Subcomplex.lift_ι]
        ext ⟨⟨m⟩⟩ s
        rfl)

end Chiral

/-- Topological chiral homology (Lurie, Higher Algebra, Definition 5.5.2.6) over `U = ℝ¹` of an
algebra on `E_{ℝ¹}`, namely the commutative algebra `1` of the cocartesian symmetric monoidal poset
`(ℕ, ≤, max, 0)`. The result is `∫_{ℝ¹} 1 = 1`. -/
def chiralLine :
    Topology.TopologicalChiralHomology Model.p
      Chiral.algOne (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) :=
  Chiral.chiralHomologyLine

/-- The colimit formula (Lurie, Higher Algebra, Remark 5.5.2.7) in `(ℕ, ≤, max, 0)`:
`colim_{V ∈ Disj(ℝ¹)} ⊗ᵢ 1 = 1`. -/
def tensorLine :
    SSet.TensorColimit Model.p
      (Topology.discreteNerveMap
          (Chiral.subIncl ⋙ Chiral.compsAll 1 (EuclideanSpace ℝ (Fin 1))) ≫
        Topology.OpenDisk.tensorToManifoldLittleCubesNerve
            1 (EuclideanSpace ℝ (Fin 1)) ≫
          Chiral.algOne) :=
  Chiral.tensorColimitLine

/-- Factorization homology (Lurie, Higher Algebra, §5.5, p. 964) of the nonunital algebra `1` of
`(ℕ, ≤, max, 0)`, computed as a colimit over `Disj(ℝ¹)^nu`: `∫_{ℝ¹} 1 = 1`. -/
def factorizationLine :
    Topology.FactorizationHomology 1
      (EuclideanSpace ℝ (Fin 1)) Model.p Chiral.algOneNu :=
  Chiral.factorizationHomologyLine

end HT.Witnesses.AlgebraicTopology.FactorizationHomology.TopologicalChiral
