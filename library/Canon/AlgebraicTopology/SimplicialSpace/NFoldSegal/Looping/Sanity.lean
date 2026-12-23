import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping
import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping.Widening.Agreement

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval Topology
open CategoryTheory.NFoldSimplicialObject

namespace LoopingSanity

/-- The unit interval is path connected. -/
theorem pathConnectedSpace_unitInterval : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)

/-- Identities are weak homotopy equivalences. -/
theorem weq_id (X : DeltaGenerated.{0}) : DeltaGenerated.weakHomotopyEquivalences (𝟙 X) := by
  refine ⟨⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩, fun n x => ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩⟩
  · induction a
    induction b
    exact h
  · induction b
    rfl
  · revert h
    exact Quotient.inductionOn₂ (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
      (s₂ := GenLoop.Homotopic.setoid (Fin n) x) a b fun _ _ h => h
  · exact Quotient.inductionOn (s := GenLoop.Homotopic.setoid (Fin n) x) b
      fun _ => rfl

/-- A bijection onto a space in which every path is constant is a weak equivalence. -/
theorem weq_of_bijective {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    DeltaGenerated.weakHomotopyEquivalences f := by
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (hf.1 (hB _ _ (Quotient.exact h)))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => hf.1 (hB _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩))
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    let c₀ : Fin n → I := fun _ => 0
    have : PathConnectedSpace I := pathConnectedSpace_unitInterval
    have hq : ∀ c, q c = q c₀ := fun c => hB _ _
      ((PathConnectedSpace.joined c c₀).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q c₀)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq t).symm.trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq c).symm

/-- A map between one-point spaces is a weak homotopy equivalence. -/
theorem weq_of_subsingleton {A B : DeltaGenerated.{0}} (f : A ⟶ B) (hA : ∀ a b : A, a = b)
    (hB : ∀ a b : B, a = b) (a : A) : DeltaGenerated.weakHomotopyEquivalences f :=
  weq_of_bijective f (fun a b _ => hB a b) ⟨fun x y _ => hA x y, fun _ => ⟨a, hB _ _⟩⟩

/-- A weak equivalence onto a space in which every path is constant is surjective. -/
theorem surjective_of_weq {A B : DeltaGenerated.{0}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : DeltaGenerated.weakHomotopyEquivalences f) :
    Function.Surjective f.hom.hom := fun b => by
  obtain ⟨c, hc⟩ := hf.1.2 (.mk b)
  induction c with | mk a => ?_
  exact ⟨a, hB _ _ (Quotient.exact hc)⟩

/-- In the Delta-generated coreflection of a discrete space every path is constant. -/
theorem eq_of_joined_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  have := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    ((DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.discrete.obj Y)).hom.comp
      γ.toContinuousMap).continuous (x := 0) (y := 1)
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, γ.source, γ.target] at this
  exact this

/-- The one-point space. -/
abbrev pt : DeltaGenerated.{0} := DeltaGenerated.of PUnit.{1}

/-- The map to the point. -/
def toPoint (A : DeltaGenerated.{0}) : A ⟶ pt :=
  ObjectProperty.homMk (TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩)

/-- The constant n-fold simplicial space at a point. -/
abbrev ptN (n : ℕ) : NFoldSimplicialObject n DeltaGenerated.{0} := (Functor.const _).obj pt

/-- The constant point is an n-fold Segal space. -/
theorem isSegalSpace_ptN (n : ℕ) : NFoldSimplicialObject.IsSegalSpace (ptN n) := by
  unfold NFoldSimplicialObject.IsSegalSpace
  refine ⟨fun p k m => ?_, fun p k k' => ?_⟩
  · exact weq_of_subsingleton _ (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
      (fun a b => Subtype.ext (Prod.ext (funext fun _ => Subsingleton.elim (α := PUnit) _ _)
        (funext fun _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)))
      PUnit.unit
  · exact weq_id pt

/-- The nerve of `[1] = {0 < 1}`. -/
abbrev intervalSS : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o Fin 2
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The discrete nerve of `[1]` in the first direction, `X_{a,•} = N([1])_a`. -/
abbrev nerveN (N : ℕ) : NFoldSimplicialObject (N + 1) DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ intervalSS ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The vertex `b ∈ {0, 1}` of the nerve. -/
def vtx (N : ℕ) (b : Fin 2) : (nerveN N).obj fun _ => op ⦋0⦌ :=
  (OrderHom.const (Fin 1) b : Fin 1 →o Fin 2)

/-- A point of `X_{0,k}` as a monotone map `[0] → [1]`. -/
def vertFn {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} (v : (level (nerveN N) 0).obj k) :
    Fin 1 →o Fin 2 := v

/-- A point of `X_{1,k}` as a monotone map `[1] → [1]`. -/
def edgeFn {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} (f : (level (nerveN N) 1).obj k) :
    Fin 2 →o Fin 2 := f

/-- Points of `X_{0,k}` are determined by their value. -/
theorem vertFn_ext {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} {u v : (level (nerveN N) 0).obj k}
    (h : vertFn u 0 = vertFn v 0) : u = v := by
  have h' : ∀ i : Fin 1, vertFn u i = vertFn v i := fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact h
  exact (OrderHom.ext _ _ (funext h') : vertFn u = vertFn v)

/-- Points of `X_{1,k}` are determined by their two values. -/
theorem edgeFn_ext {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} {f g : (level (nerveN N) 1).obj k}
    (h₀ : edgeFn f 0 = edgeFn g 0) (h₁ : edgeFn f 1 = edgeFn g 1) : f = g := by
  have h' : ∀ i : Fin 2, edgeFn f i = edgeFn g i := fun i => by
    fin_cases i
    exacts [h₀, h₁]
  exact (OrderHom.ext _ _ (funext h') : edgeFn f = edgeFn g)

/-- Every path in `X_{0,k}` is constant. -/
theorem path_const {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} (γ : C(I, (level (nerveN N) 0).obj k))
    (t : I) : γ t = γ 0 := by
  have : PathConnectedSpace I := pathConnectedSpace_unitInterval
  exact eq_of_joined_discrete (Y := Fin 1 →o Fin 2) _ _
    ((PathConnectedSpace.joined t 0).map γ.continuous)

/-- The face `d₁` (source) evaluates an edge at `0`. -/
theorem vertFn_δ_one {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} (f : (level (nerveN N) 1).obj k) :
    vertFn ((((curryAt 0 (nerveN N)).map (δ (n := 0) 1).op).app k).hom.hom f) 0 =
      edgeFn f 0 := rfl

/-- The face `d₀` (target) evaluates an edge at `1`. -/
theorem vertFn_δ_zero {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} (f : (level (nerveN N) 1).obj k) :
    vertFn ((((curryAt 0 (nerveN N)).map (δ (n := 0) 0).op).app k).hom.hom f) 0 =
      edgeFn f 1 := rfl

/-- The degenerate image of a vertex keeps its value. -/
theorem vertFn_degen {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} (b : Fin 2) :
    vertFn (degen (nerveN N) (vtx N b) k) 0 = b := rfl

/-- `Hom(a, b)` of the nerve has at most one point (the edge `a → b`, constant paths). -/
theorem nerve_hom_ext {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} {a b : Fin 2}
    (p q : homSpace (nerveN N) (vtx N a) (vtx N b) k) : p = q := by
  have e₀ : ∀ r : homSpace (nerveN N) (vtx N a) (vtx N b) k, edgeFn r.1.2.1 0 = a := fun r =>
    (vertFn_δ_one r.1.2.1).symm.trans ((congrArg (fun v => vertFn v 0)
      (r.2.2.1.symm.trans ((path_const r.1.1 1).trans r.2.1))).trans (vertFn_degen a))
  have e₁ : ∀ r : homSpace (nerveN N) (vtx N a) (vtx N b) k, edgeFn r.1.2.1 1 = b := fun r =>
    (vertFn_δ_zero r.1.2.1).symm.trans ((congrArg (fun v => vertFn v 0)
      (r.2.2.2.1.symm.trans ((path_const r.1.2.2 1).symm.trans r.2.2.2.2))).trans (vertFn_degen b))
  refine Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_)
    (Prod.ext (edgeFn_ext ((e₀ p).trans (e₀ q).symm) ((e₁ p).trans (e₁ q).symm))
      (ContinuousMap.ext fun t => ?_)))
  · exact (path_const p.1.1 t).trans (p.2.1.trans (q.2.1.symm.trans (path_const q.1.1 t).symm))
  · exact (path_const p.1.2.2 t).trans ((path_const p.1.2.2 1).symm.trans (p.2.2.2.2.trans
      (q.2.2.2.2.symm.trans ((path_const q.1.2.2 1).trans (path_const q.1.2.2 t).symm))))

/-- `Hom_Y(a, b)_k` has at most one point when every level of `Y` does. -/
theorem homSpace_eq_of_subsingleton {M : ℕ} (Y : NFoldSimplicialObject (M + 1) DeltaGenerated.{0})
    (a b : Y.obj fun _ => op ⦋0⦌) (k : Fin M → SimplexCategoryᵒᵖ)
    (h : ∀ t (u v : Y.obj t), u = v) (p q : homSpace Y a b k) : p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => h _ _ _)
    (Prod.ext (h _ _ _) (ContinuousMap.ext fun _ => h _ _ _)))

/-- The index of `globSlice 0` at `k` is `(0, k_2, …, k_n)`. -/
theorem globSlice_zero_index {M : ℕ} (k : Fin (M + 1) → SimplexCategoryᵒᵖ) :
    (Functor.pi' (fun j : Fin (M + 1) => if j < 0 then
      (Functor.const (Fin (M + 1) → SimplexCategoryᵒᵖ)).obj (op ⦋1⦌) else if j = 0 then
        (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j)).obj k =
      (insertCoordinate 0).obj (op ⦋0⦌, Fin.tail k) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [insertCoordinate]
  · simp [insertCoordinate, Fin.succ_ne_zero, Fin.tail]

/-- Two joined points of `Hom_X(x,y)_k` have joined edges in `X_{1,k}`. -/
theorem joined_edge {M : ℕ} (X : NFoldSimplicialObject (M + 1) DeltaGenerated.{0})
    (x y : X.obj fun _ => op ⦋0⦌) (k : Fin M → SimplexCategoryᵒᵖ)
    (p q : (homObject X x y).obj k) (h : Joined p q) :
    Joined (X := (level X 1).obj k) (p : homSpace X x y k).1.2.1 (q : homSpace X x y k).1.2.1 :=
  h.map ((continuous_fst.comp (continuous_snd.comp continuous_subtype_val)).comp
    (DeltaGenerated.coreflectorAdjunction.counit.app (TopCat.of (homSpace X x y k))).hom.continuous)

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The discrete nerve of `B(ℤ/2)` in the first direction, `X_{a,•} = N(B(ℤ/2))_a`. -/
abbrev bz2N (N : ℕ) : NFoldSimplicialObject (N + 1) DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ nerve (SingleObj Z2) ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

/-- The unique object of `B(ℤ/2)`. -/
def bz2Pt (N : ℕ) : (bz2N N).obj fun _ => op ⦋0⦌ :=
  ComposableArrows.mk₀ (SingleObj.star Z2)

/-- Points of `X_{0,k}` of `N(B(ℤ/2))` are all equal. -/
theorem bz2_vert_eq {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ} (u v : (level (bz2N N) 0).obj k) :
    u = v :=
  ComposableArrows.ext₀ (C := SingleObj Z2) (F := u) (G := v) rfl

/-- The loop `(x, g, x)` of `B(ℤ/2)` at level `k` with edge `g`. -/
def bz2Loop (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) (g : Z2) :
    homSpace (bz2N N) (bz2Pt N) (bz2Pt N) k :=
  ⟨(ContinuousMap.const _ (degen _ (bz2Pt N) k),
    (ComposableArrows.mk₁ (C := SingleObj Z2) (X₀ := SingleObj.star Z2)
      (X₁ := SingleObj.star Z2) g : (level (bz2N N) 1).obj k),
    ContinuousMap.const _ (degen _ (bz2Pt N) k)),
    rfl, bz2_vert_eq _ _, bz2_vert_eq _ _, rfl⟩

/-- `c ~ c'` on `[a] × [b]`-grids in `ℤ/2` when `c - c'` has the form `u i + v j`. -/
def gridSetoid (a b : ℕ) : Setoid (Fin (a + 1) → Fin (b + 1) → ZMod 2) where
  r c c' := ∃ (u : Fin (a + 1) → ZMod 2) (v : Fin (b + 1) → ZMod 2),
    ∀ i j, c i j - c' i j = u i + v j
  iseqv := ⟨fun _ => ⟨0, 0, fun _ _ => by simp⟩,
    fun ⟨u, v, h⟩ => ⟨-u, -v, fun i j => by rw [Pi.neg_apply, Pi.neg_apply, ← neg_sub, h, neg_add]⟩,
    fun ⟨u, v, h⟩ ⟨u', v', h'⟩ => ⟨u + u', v + v', fun i j => by
      rw [Pi.add_apply, Pi.add_apply, ← sub_add_sub_cancel, h, h']
      ring⟩⟩

/-- The double nerve of the 2-category with one object, one 1-morphism and 2-morphisms
`ℤ/2`: `X_{a,b}` is `ℤ/2`-valued functions on `[a] × [b]` modulo those of the form `u i + v j`,
with structure maps by precomposition. -/
def gridSS : (Fin 2 → SimplexCategoryᵒᵖ) ⥤ Type where
  obj t := Quotient (gridSetoid (t 0).unop.len (t 1).unop.len)
  map {t t'} f := TypeCat.ofHom (Quotient.map
    (fun c i j => c ((f 0).unop.toOrderHom i) ((f 1).unop.toOrderHom j))
    fun _ _ ⟨u, v, h⟩ => ⟨fun i => u ((f 0).unop.toOrderHom i),
      fun j => v ((f 1).unop.toOrderHom j), fun _ _ => h _ _⟩)
  map_id t := by
    ext q
    induction q using Quotient.inductionOn
    rfl
  map_comp f g := by
    ext q
    induction q using Quotient.inductionOn
    rfl

/-- The 2-fold model `gridSS` as a discrete 2-fold simplicial space. -/
abbrev gridN : NFoldSimplicialObject 2 DeltaGenerated.{0} :=
  gridSS ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The unique object of `gridN`. -/
def gridPt : gridN.obj fun _ => op ⦋0⦌ := (⟦fun _ _ => 0⟧ : Quotient (gridSetoid 0 0))

/-- `X_{0,b}` of `gridN` has one point. -/
theorem grid_vert_eq (b : ℕ) (u v : Quotient (gridSetoid 0 b)) : u = v := by
  induction u using Quotient.inductionOn with | h c => ?_
  induction v using Quotient.inductionOn with | h c' => ?_
  refine Quotient.sound ⟨0, fun j => c 0 j - c' 0 j, fun i j => ?_⟩
  rw [Fin.fin_one_eq_zero i, Pi.zero_apply, zero_add]

/-- `X_{a,0}` of `gridN` has one point. -/
theorem grid_hor_eq (a : ℕ) (u v : Quotient (gridSetoid a 0)) : u = v := by
  induction u using Quotient.inductionOn with | h c => ?_
  induction v using Quotient.inductionOn with | h c' => ?_
  refine Quotient.sound ⟨fun i => c i 0 - c' i 0, 0, fun i j => ?_⟩
  rw [Fin.fin_one_eq_zero j, Pi.zero_apply, add_zero]

/-- The 2-cell `c ∈ X_{1,1}` with `c(1,1) = ε` and `0` elsewhere, as a point of
`Ω_*(gridN)` at level `[1]` with constant paths. -/
def gridCell (ε : ZMod 2) :
    homSpace gridN gridPt gridPt ((insertCoordinate 0).obj (op ⦋1⦌, fun i => i.elim0)) :=
  ⟨(ContinuousMap.const _ (degen _ gridPt _),
    (⟦fun i j => if i = 1 ∧ j = 1 then ε else 0⟧ : Quotient (gridSetoid 1 1)),
    ContinuousMap.const _ (degen _ gridPt _)),
    grid_vert_eq 1 _ _, grid_vert_eq 1 _ _, grid_vert_eq 1 _ _, grid_vert_eq 1 _ _⟩

/-- `Ω_*(gridN)` has one point at level `[0]`. -/
theorem grid_loop_zero_eq
    (p q : homSpace gridN gridPt gridPt ((insertCoordinate 0).obj (op ⦋0⦌, fun i => i.elim0))) :
    p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => grid_vert_eq 0 _ _)
    (Prod.ext (grid_hor_eq 1 _ _) (ContinuousMap.ext fun _ => grid_vert_eq 0 _ _)))

/-- The point `(1_*, gridCell ε, 1_*)` of `Ω²_*(gridN)`. -/
def gridLoop2 (ε : ZMod 2) :
    homSpace (homObject gridN gridPt gridPt) (idLoop gridN gridPt) (idLoop gridN gridPt)
      (fun i => i.elim0) :=
  ⟨(ContinuousMap.const _ (degen _ (idLoop gridN gridPt) _), gridCell ε,
    ContinuousMap.const _ (degen _ (idLoop gridN gridPt) _)), rfl, grid_loop_zero_eq _ _,
    grid_loop_zero_eq _ _, rfl⟩

/-- Characterisation: in the nerve of `[1]`, `Hom(0, 1)` is levelwise weakly contractible (the
single edge `0 → 1`). -/
theorem homObject_nerve_zero_one (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences
      (toPoint ((homObject (nerveN N) (vtx N 0) (vtx N 1)).obj k)) := by
  let p : homSpace (nerveN N) (vtx N 0) (vtx N 1) k :=
    ⟨(ContinuousMap.const _ (degen _ (vtx N 0) k), (OrderHom.id : Fin 2 →o Fin 2),
      ContinuousMap.const _ (degen _ (vtx N 1) k)), rfl, vertFn_ext rfl, vertFn_ext rfl, rfl⟩
  exact weq_of_subsingleton _ (fun u v => nerve_hom_ext u v)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _) p

/-- Non-instance: in the nerve of `[1]` there is no morphism `1 → 0`: `Hom(1, 0)` is empty. -/
theorem isEmpty_homObject_nerve_one_zero (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) :
    IsEmpty ((homObject (nerveN N) (vtx N 1) (vtx N 0)).obj k) := by
  refine ⟨fun r => ?_⟩
  change homSpace (nerveN N) (vtx N 1) (vtx N 0) k at r
  have h₀ : edgeFn r.1.2.1 0 = 1 := (vertFn_δ_one r.1.2.1).symm.trans
    ((congrArg (fun v => vertFn v 0) (r.2.2.1.symm.trans ((path_const r.1.1 1).trans r.2.1))).trans
      (vertFn_degen 1))
  have h₁ : edgeFn r.1.2.1 1 = 0 := (vertFn_δ_zero r.1.2.1).symm.trans
    ((congrArg (fun v => vertFn v 0) (r.2.2.2.1.symm.trans
      ((path_const r.1.2.2 1).symm.trans r.2.2.2.2))).trans (vertFn_degen 0))
  have hm := (edgeFn r.1.2.1).monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [h₀, h₁] at hm
  exact absurd hm (by decide)

/-- The constant n-fold simplicial space at `A`. -/
abbrev constN (n : ℕ) (A : DeltaGenerated.{0}) : NFoldSimplicialObject n DeltaGenerated.{0} :=
  (Functor.const _).obj A

/-- Characterisation: in the constant space at `A`, `Hom(a, b)_k` is nonempty exactly when `a` and
`b` lie in one path component of `A`, so the fibre products are homotopy, not strict, ones. -/
theorem nonempty_homObject_constN_iff {M : ℕ} (A : DeltaGenerated.{0}) (a b : A)
    (k : Fin M → SimplexCategoryᵒᵖ) :
    Nonempty ((homObject (constN (M + 1) A) a b).obj k) ↔ Joined a b := by
  constructor
  · rintro ⟨p⟩
    change homSpace (constN (M + 1) A) a b k at p
    exact Joined.trans (X := A) (y := p.1.2.1) ⟨⟨p.1.1, p.2.1, p.2.2.1⟩⟩
      ⟨⟨p.1.2.2, p.2.2.2.1, p.2.2.2.2⟩⟩
  · rintro ⟨γ⟩
    let p : homSpace (constN (M + 1) A) a b k :=
      ⟨(ContinuousMap.const _ a, a, γ.toContinuousMap), rfl, rfl, γ.source, γ.target⟩
    exact ⟨p⟩

/-- The real line as a Delta-generated space. -/
abbrev lineSpace : DeltaGenerated.{0} := DeltaGenerated.of (Fin 1 → ℝ)

/-- Characterisation: in the constant space at the real line there is a morphism from `0` to the
different point `1`, although no element of `X_{1,k}` has faces `0` and `1`. -/
theorem nonempty_homObject_line (k : Fin 0 → SimplexCategoryᵒᵖ) :
    (0 : Fin 1 → ℝ) ≠ 1 ∧
      Nonempty ((homObject (constN 1 lineSpace) (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ)).obj k) :=
  ⟨zero_ne_one, (nonempty_homObject_constN_iff lineSpace _ _ k).2
    (PathConnectedSpace.joined (0 : Fin 1 → ℝ) 1)⟩

/-- Non-instance: in the constant space at a discrete space, `Hom(a, b)_k` is empty for `a ≠ b`. -/
theorem isEmpty_homObject_constN_discrete {Y : Type}
    (a b : TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)) (hab : a ≠ b)
    (k : Fin 0 → SimplexCategoryᵒᵖ) :
    IsEmpty ((homObject (constN 1 (TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Y)))
      a b).obj k) :=
  not_nonempty_iff.1 fun h =>
    hab (eq_of_joined_discrete a b ((nonempty_homObject_constN_iff _ a b k).1 h))

/-- The loop `t ↦ s t (1 - t)` at `0` in the real line, continuous in `(s, t)`. -/
def lineLoop : C((Fin 1 → ℝ) × I, Fin 1 → ℝ) :=
  ⟨fun p i => p.1 i * (p.2 : ℝ) * (1 - (p.2 : ℝ)), by fun_prop⟩

/-- The family `s ↦ (0, 0, t ↦ s t (1 - t))` of loops at `0` in the constant line, as a
continuous map to `Hom(0, 0)_k`. -/
def lineLoops {M : ℕ} (k : Fin M → SimplexCategoryᵒᵖ) :
    C(Fin 1 → ℝ, homSpace (constN (M + 1) lineSpace) (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) k) where
  toFun s := ⟨(ContinuousMap.const _ (0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ), lineLoop.curry s),
    rfl, rfl, funext fun i => show s i * ((0 : I) : ℝ) * (1 - ((0 : I) : ℝ)) = 0 by simp,
    funext fun i => show s i * ((1 : I) : ℝ) * (1 - ((1 : I) : ℝ)) = 0 by simp⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_const.prodMk (continuous_const.prodMk lineLoop.curry.continuous)) _

/-- Characterisation: in the constant line all loops `t ↦ s t (1 - t)` at `0` are joined inside
`Hom(0, 0)_k`, different `s` giving different points (a path space, not a discrete one). -/
theorem joined_lineLoops {M : ℕ} (k : Fin M → SimplexCategoryᵒᵖ) :
    lineLoops k 0 ≠ lineLoops k 1 ∧
      Joined (X := (homObject (constN (M + 1) lineSpace) (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)).obj k)
        (lineLoops k 0) (lineLoops k 1) := by
  refine ⟨fun h => ?_, ?_⟩
  · have e : ((0 : ℝ) * (1 / 2) * (1 - 1 / 2)) = (1 : ℝ) * (1 / 2) * (1 - 1 / 2) :=
      congrFun (DFunLike.congr_fun (congrArg (fun p : homSpace (constN (M + 1) lineSpace)
        (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) k => p.1.2.2) h) ⟨1 / 2, by norm_num, by norm_num⟩) 0
    norm_num at e
  · exact (PathConnectedSpace.joined (0 : Fin 1 → ℝ) 1).map
      ((IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun n => Fin n → ℝ) (lineLoops k)).2
        (lineLoops k).continuous)

/-- Value check: a structure map of `Hom(0, 0)` of the constant line keeps each loop
`t ↦ s t (1 - t)`, non-constant ones included. -/
theorem homTop_map_lineLoops {M : ℕ} {k k' : Fin M → SimplexCategoryᵒᵖ} (φ : k ⟶ k')
    (s : Fin 1 → ℝ) :
    ((homTop (constN (M + 1) lineSpace) (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)).map φ).hom
      (lineLoops k s) = lineLoops k' s :=
  rfl

/-- Degenerate: `Hom(*, *)` of the constant point is levelwise weakly contractible. -/
theorem homObject_ptN (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences
      (toPoint ((homObject (ptN (N + 1)) PUnit.unit PUnit.unit).obj k)) :=
  weq_of_subsingleton _ (fun u v => homSpace_eq_of_subsingleton (ptN (N + 1)) _ _ _
      (fun _ _ _ => Subsingleton.elim (α := PUnit) _ _) u v)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (⟨(ContinuousMap.const _ PUnit.unit, PUnit.unit, ContinuousMap.const _ PUnit.unit),
      rfl, rfl, rfl, rfl⟩ : homSpace (ptN (N + 1)) PUnit.unit PUnit.unit k)

/-- Characterisation: `Ω_0` of the nerve of `[1]` is levelwise weakly contractible (`End(0)` is
the identity alone), although the space `X_{1,k}` of all edges has three points. -/
theorem looping_nerve_zero (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences (toPoint ((looping (nerveN N) (vtx N 0)).obj k)) := by
  let p : homSpace (nerveN N) (vtx N 0) (vtx N 0) k :=
    ⟨(ContinuousMap.const _ (degen _ (vtx N 0) k), (OrderHom.const (Fin 2) (0 : Fin 2)),
      ContinuousMap.const _ (degen _ (vtx N 0) k)), rfl, vertFn_ext rfl, vertFn_ext rfl, rfl⟩
  exact weq_of_subsingleton _ (fun u v => nerve_hom_ext (a := 0) (b := 0) u v)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _) p

/-- Degenerate: the looping of the constant point is levelwise weakly contractible. -/
theorem looping_ptN (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences
      (toPoint ((looping (ptN (N + 1)) PUnit.unit).obj k)) :=
  weq_of_subsingleton _ (fun u v => homSpace_eq_of_subsingleton (ptN (N + 1)) _ _ _
      (fun _ _ _ => Subsingleton.elim (α := PUnit) _ _) u v)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (⟨(ContinuousMap.const _ PUnit.unit, PUnit.unit, ContinuousMap.const _ PUnit.unit),
      rfl, rfl, rfl, rfl⟩ : homSpace (ptN (N + 1)) PUnit.unit PUnit.unit k)

/-- Degenerate: `Ω^0_x(X) = X`. -/
theorem iteratedLooping_zero {m : ℕ} (X : NFoldSimplicialObject m DeltaGenerated.{0})
    (x : X.obj fun _ => op ⦋0⦌) : iteratedLooping 0 X x = X := rfl

/-- `Ω^1_x(X)` is the looping `Ω_x(X)`. -/
theorem iteratedLooping_one {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{0})
    (x : X.obj fun _ => op ⦋0⦌) : iteratedLooping 1 X x = looping X x := rfl

/-- `Ω^2_x(X) = Ω_{1_x}(Ω_x(X))`, looped again at the identity loop. -/
theorem iteratedLooping_two {m : ℕ} (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{0})
    (x : X.obj fun _ => op ⦋0⦌) :
    iteratedLooping 2 X x = looping (looping X x) (idLoop X x) := rfl

/-- The recursion `Ω^{k+1}_x(X) = Ω_x(Ω^k_x(X))`, looped at `x` as a trivial k-morphism; `X` and `x`
are carried along the equality `m + (k + 1) = (m + 1) + k`. -/
theorem iteratedLooping_succ {m : ℕ} (k : ℕ)
    (X : NFoldSimplicialObject (m + (k + 1)) DeltaGenerated.{0}) (x : X.obj fun _ => op ⦋0⦌)
    (e : m + (k + 1) = m + 1 + k) :
    iteratedLooping (k + 1) X x =
      looping (iteratedLooping k (Pointed.castDim e ⟨X, x⟩).1 (Pointed.castDim e ⟨X, x⟩).2)
        (iteratedIdentityLoop k (Pointed.castDim e ⟨X, x⟩).1 (Pointed.castDim e ⟨X, x⟩).2) :=
  iteratedLooping_succ_eq_looping k X x e

/-- The only loop at a vertex of the nerve of `[1]` is the identity. -/
theorem subsingleton_iteratedLooping_one_nerve (N : ℕ) (b : Fin 2) (k : Fin N → SimplexCategoryᵒᵖ) :
    Subsingleton ((iteratedLooping 1 (nerveN N) (vtx N b)).obj k) :=
  ⟨fun u v => nerve_hom_ext u v⟩

/-- Characterisation: the double looping `Ω²_0` of the 2-fold nerve `X_{a,b} = N([1])_a` is
weakly contractible, a loop of identity loops (the top space `X_{1,1}` has three points). -/
theorem iteratedLooping_two_nerve (k : Fin 0 → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences
      (toPoint ((iteratedLooping (m := 0) 2 (nerveN 1) (vtx 1 0)).obj k)) := by
  obtain rfl : k = fun _ => op ⦋0⦌ := funext fun i => i.elim0
  refine weq_of_subsingleton _ (fun u v => ?_) (fun _ _ => Subsingleton.elim (α := PUnit) _ _) ?_
  · exact homSpace_eq_of_subsingleton (homObject (nerveN 1) (vtx 1 0) (vtx 1 0)) _ _ _
      (fun _ u v => nerve_hom_ext u v) u v
  · exact idLoop (homObject (nerveN 1) (vtx 1 0) (vtx 1 0)) (idLoop (nerveN 1) (vtx 1 0))

/-- Characterisation: `Ω¹_*` of the discrete nerve of `B(ℤ/2)` is not levelwise weakly contractible:
the loops with edges `1` and the generator lie in different path components. -/
theorem not_weq_iteratedLooping_one_bz2 (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) :
    ¬ DeltaGenerated.weakHomotopyEquivalences
      (toPoint ((iteratedLooping (m := N) 1 (bz2N N) (bz2Pt N)).obj k)) := by
  intro h
  have hj : Joined (X := (homObject (bz2N N) (bz2Pt N) (bz2Pt N)).obj k)
      (bz2Loop N k 1) (bz2Loop N k (Multiplicative.ofAdd 1)) :=
    Quotient.exact (h.1.1 (a₁ := .mk (bz2Loop N k 1))
      (a₂ := .mk (bz2Loop N k (Multiplicative.ofAdd 1))) rfl)
  have he := eq_of_joined_discrete (Y := ComposableArrows (SingleObj Z2) 1) _ _
    (joined_edge (bz2N N) _ _ k _ _ hj)
  have e : (1 : Z2) = Multiplicative.ofAdd 1 :=
    congrArg (fun F : ComposableArrows (SingleObj Z2) 1 => (F.hom : Z2)) he
  exact absurd e (by decide)

/-- Characterisation: `Ω²_*` of the 2-fold model with one object, one 1-morphism and two 2-cells
`0, 1 ∈ ℤ/2` on it is not weakly contractible: the two 2-cells on the identity `1_*` lie in
different path components. -/
theorem not_weq_iteratedLooping_two_grid (k : Fin 0 → SimplexCategoryᵒᵖ) :
    ¬ DeltaGenerated.weakHomotopyEquivalences
      (toPoint ((iteratedLooping (m := 0) 2 gridN gridPt).obj k)) := by
  obtain rfl : k = fun i => i.elim0 := funext fun i => i.elim0
  intro h
  have hj : Joined (X := (homObject (homObject gridN gridPt gridPt) (idLoop gridN gridPt)
      (idLoop gridN gridPt)).obj fun i => i.elim0) (gridLoop2 0) (gridLoop2 1) :=
    Quotient.exact (h.1.1 (a₁ := .mk (gridLoop2 0)) (a₂ := .mk (gridLoop2 1)) rfl)
  have he := eq_of_joined_discrete (Y := Quotient (gridSetoid 1 1)) _ _
    (joined_edge gridN _ _ _ _ _ (joined_edge (homObject gridN gridPt gridPt) _ _ _ _ _ hj))
  obtain ⟨u, v, huv⟩ := Quotient.exact (s := gridSetoid 1 1) he
  have h₀₀ := huv 0 0
  have h₀₁ := huv 0 1
  have h₁₀ := huv 1 0
  have h₁₁ := huv 1 1
  simp only [Fin.isValue, zero_ne_one, and_false, false_and, and_self, ite_true, ite_false,
    sub_self] at h₀₀ h₀₁ h₁₀ h₁₁
  have e : (-1 : ZMod 2) = 0 := by linear_combination h₁₁ - h₁₀ - h₀₁ + h₀₀
  exact absurd e (by decide)

/-- The terminal n-fold Segal space `*` is connected. -/
theorem isConnectedSegalSpace_ptN (N : ℕ) : IsConnectedSegalSpace (ptN (N + 1)) PUnit.unit :=
  ⟨isSegalSpace_ptN _, fun _ => weq_of_subsingleton _
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _) PUnit.unit⟩

/-- Test (non-instance): the nerve of `[1]`, whose space of objects is the discrete two-point
space, is not connected at any object. -/
theorem not_isConnectedSegalSpace_nerve (x : (nerveN 0).obj fun _ => op ⦋0⦌) :
    ¬ IsConnectedSegalSpace (nerveN 0) x := by
  intro h
  have hs := surjective_of_weq _ (fun a b hab => eq_of_joined_discrete (Y := Fin 1 →o Fin 2)
    a b hab) (h.2 fun i => i.elim0)
  obtain ⟨u, hu⟩ := hs (OrderHom.const (Fin 1) (0 : Fin 2) : Fin 1 →o Fin 2)
  obtain ⟨w, hw⟩ := hs (OrderHom.const (Fin 1) (1 : Fin 2) : Fin 1 →o Fin 2)
  have e := congrArg (fun v : Fin 1 →o Fin 2 => v 0) (hu.symm.trans hw)
  exact absurd e (by decide)

/-- 0-connectedness (Definition 3.20 at `j = 0`) is connectedness (Definition 3.13) at
some object. -/
theorem isJConnectedSegalSpace_zero_iff {M : ℕ}
    (X : NFoldSimplicialObject (M + 1) DeltaGenerated.{0}) :
    IsJConnectedSegalSpace 0 X ↔ ∃ x, IsConnectedSegalSpace X x := by
  let P : (Fin (M + 1) → SimplexCategoryᵒᵖ) → (X.obj fun _ => op ⦋0⦌) → Prop := fun t x =>
    DeltaGenerated.weakHomotopyEquivalences
      (pointMap (Y := X.obj t) ((X.map (fromZero t)).hom.hom x))
  constructor
  · rintro ⟨hX, x, hx⟩
    refine ⟨x, hX, fun k => ?_⟩
    have e := globSlice_zero_index (Fin.cons (op ⦋0⦌) k)
    rw [Fin.tail_cons] at e
    exact Eq.subst (motive := fun t => P t x) e (hx (Fin.cons (op ⦋0⦌) k))
  · rintro ⟨x, hX, hx⟩
    refine ⟨hX, x, fun k => ?_⟩
    exact Eq.subst (motive := fun t => P t x) (globSlice_zero_index k).symm (hx (Fin.tail k))

/-- Degenerate: the constant point is j-connected for every `j`. -/
theorem isJConnectedSegalSpace_ptN (N : ℕ) (j : Fin (N + 1)) :
    IsJConnectedSegalSpace j (ptN (N + 1)) :=
  ⟨isSegalSpace_ptN _, PUnit.unit, fun _ => weq_of_subsingleton _
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _) PUnit.unit⟩

/-- Non-instance: the nerve of `[1]` is not 0-connected (its objects form two points). -/
theorem not_isJConnectedSegalSpace_nerve : ¬ IsJConnectedSegalSpace 0 (nerveN 0) := by
  rintro ⟨-, x, hx⟩
  have hs := surjective_of_weq _ (fun a b hab => eq_of_joined_discrete (Y := Fin 1 →o Fin 2)
    a b hab) (hx fun _ => op ⦋0⦌)
  obtain ⟨u, hu⟩ := hs (OrderHom.const (Fin 1) (0 : Fin 2) : Fin 1 →o Fin 2)
  obtain ⟨w, hw⟩ := hs (OrderHom.const (Fin 1) (1 : Fin 2) : Fin 1 →o Fin 2)
  have e := congrArg (fun v : Fin 1 →o Fin 2 => v 0) (hu.symm.trans hw)
  exact absurd e (by decide)

/-- Non-instance: the 2-fold discrete nerve of `B(ℤ/2)` is not 1-connected: its objects form a
point, but `X_{1,0}` has the two points `1, g ∈ ℤ/2`. -/
theorem not_isJConnectedSegalSpace_one_bz2 : ¬ IsJConnectedSegalSpace 1 (bz2N 1) := by
  rintro ⟨-, x, hx⟩
  have hs := surjective_of_weq _ (fun a b hab =>
    eq_of_joined_discrete (Y := ComposableArrows (SingleObj Z2) 1) a b hab) (hx fun _ => op ⦋0⦌)
  obtain ⟨u, hu⟩ := hs (ComposableArrows.mk₁ (C := SingleObj Z2) (X₀ := SingleObj.star Z2)
      (X₁ := SingleObj.star Z2) (1 : Z2))
  obtain ⟨w, hw⟩ := hs (ComposableArrows.mk₁ (C := SingleObj Z2) (X₀ := SingleObj.star Z2)
      (X₁ := SingleObj.star Z2) (Multiplicative.ofAdd 1 : Z2))
  have e : (1 : Z2) = Multiplicative.ofAdd 1 :=
    congrArg (fun F : ComposableArrows (SingleObj Z2) 1 => (F.hom : Z2)) (hu.symm.trans hw)
  exact absurd e (by decide)

end LoopingSanity

namespace LoopingSanity

/-- Value check: `fromZero` at `k = ([1])` is the codegeneracy `σ₀ : [1] → [0]`. The hom-set
`(0,…,0) ⟶ k` of `(Δᵒᵖ)ᴺ` is a singleton, so every value of this type (junk included) is the true one.
Catalogue: qt-def-mapping-space-hom-object. -/
theorem fromZero_one :
    fromZero (fun _ : Fin 1 => op ⦋1⦌) 0 = (SimplexCategory.σ (0 : Fin 1)).op :=
  Quiver.Hom.unop_inj (eq_const_to_zero _).symm

/-- Value check: the degeneracies of the two vertices of the nerve of `[1]` are different points of
`X_{0,k}` at every level `k`. -/
theorem degen_vtx_ne (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) :
    degen (nerveN N) (vtx N 0) k ≠ degen (nerveN N) (vtx N 1) k := fun h =>
  absurd (congrArg (fun v => vertFn v 0) h) (by rw [vertFn_degen, vertFn_degen]; decide)

/-- Value check: `Hom_*(*, *)_0` of the discrete nerve of `B(ℤ/2)` has two distinct points, the
loops with edges `1` and the generator; rules out the empty and the one-point type.
Catalogue: qt-def-mapping-space-hom-object. -/
theorem nontrivial_homSpace_bz2 :
    Nontrivial (homSpace (bz2N 0) (bz2Pt 0) (bz2Pt 0) fun _ => op ⦋0⦌) :=
  ⟨⟨bz2Loop 0 _ 1, bz2Loop 0 _ (Multiplicative.ofAdd 1), fun h => by
    have e : (1 : Z2) = Multiplicative.ofAdd 1 :=
      congrArg (fun p : homSpace (bz2N 0) (bz2Pt 0) (bz2Pt 0) (fun _ => op ⦋0⦌) =>
        ((p.1.2.1 : ComposableArrows (SingleObj Z2) 1).hom : Z2)) h
    exact absurd e (by decide)⟩⟩

/-- The structure map of `homTop` along the degeneracy `[1] → [0]` in the second
direction sends the loop of `B(ℤ/2)` with edge `g` to the loop with edge `g`.
Catalogue: qt-def-mapping-space-hom-object. -/
theorem homTop_map_bz2Loop (g : Z2) :
    ((homTop (bz2N 1) (bz2Pt 1) (bz2Pt 1)).map
      (fun _ => (SimplexCategory.σ (0 : Fin 1)).op :
        (fun _ : Fin 1 => op ⦋0⦌) ⟶ fun _ => op ⦋1⦌)).hom
      (bz2Loop 1 _ g) = bz2Loop 1 _ g :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => bz2_vert_eq _ _)
    (Prod.ext (ComposableArrows.ext₁ rfl rfl (by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl))
      (ContinuousMap.ext fun _ => bz2_vert_eq _ _)))

/-- Value check: for the discrete nerve of `B(ℤ/2)`, the object of `homTop` at `[0]` has two
distinct points, and its structure map along a degeneracy sends the generator loop to the
generator loop; rules out the empty / constant-point functor and a map collapsing loops.
Catalogue: qt-def-mapping-space-hom-object. -/
theorem homTop_bz2 :
    Nontrivial ((homTop (bz2N 0) (bz2Pt 0) (bz2Pt 0)).obj fun _ => op ⦋0⦌) ∧
      ((homTop (bz2N 1) (bz2Pt 1) (bz2Pt 1)).map
        (fun _ => (SimplexCategory.σ (0 : Fin 1)).op :
          (fun _ : Fin 1 => op ⦋0⦌) ⟶ fun _ => op ⦋1⦌)).hom
        (bz2Loop 1 _ (Multiplicative.ofAdd 1)) = bz2Loop 1 _ (Multiplicative.ofAdd 1) :=
  ⟨nontrivial_homSpace_bz2, homTop_map_bz2Loop _⟩

/-- Value check: the looping `Ω_*` of the discrete nerve of `B(ℤ/2)` has two distinct points at
level `[0]` (the loops `1` and `g`); rules out the empty and the one-point value (compare
`looping_nerve_zero`, weakly contractible for the nerve of `[1]`).
Catalogue: qt-def-looping. -/
theorem nontrivial_looping_bz2 :
    Nontrivial ((looping (bz2N 0) (bz2Pt 0)).obj fun _ => op ⦋0⦌) :=
  nontrivial_homSpace_bz2

/-- Value check: the identity loop of the discrete nerve of `B(ℤ/2)` has edge `1`, the
degenerate edge, and not the generator. The true value is the unit loop, which is also the
natural fallback of this type.
Catalogue: qt-def-iterated-looping. -/
theorem idLoop_bz2_edge :
    ((idLoop (bz2N 0) (bz2Pt 0) : homSpace (bz2N 0) (bz2Pt 0) (bz2Pt 0) fun _ => op ⦋0⦌).1.2.1 :
      ComposableArrows (SingleObj Z2) 1).hom = (1 : Z2) :=
  rfl

/-- `fromZero k` is the only morphism `(0,…,0) ⟶ k`: no other definition of that type differs
from it, so the choice is harmless. -/
theorem fromZero_unique {N : ℕ} {k : Fin N → SimplexCategoryᵒᵖ}
    (f : (fun _ => op ⦋0⦌) ⟶ k) : f = fromZero k :=
  funext fun _ => Quiver.Hom.unop_inj (eq_const_to_zero _)

/-- At multidegree `(0,…,0)` it is the identity: nothing is degenerated. -/
theorem fromZero_zero (N : ℕ) : fromZero (fun _ : Fin N => op ⦋0⦌) = 𝟙 _ :=
  (fromZero_unique _).symm

/-- The degeneracies commute with every structure map, so that a point of `X_{0,…,0}` gives a
constant subobject. -/
theorem fromZero_comp {N : ℕ} {k l : Fin N → SimplexCategoryᵒᵖ} (f : k ⟶ l) :
    fromZero k ≫ f = fromZero l :=
  fromZero_unique _

/-- The degeneracy of the vertex `b` of the nerve of `[1]` to any multidegree is the constant
simplex at `b`, in particular the identity edge at `b` in degree `1`. -/
theorem fromZero_vtx (N : ℕ) (b : Fin 2) (k : Fin (N + 1) → SimplexCategoryᵒᵖ)
    (i : Fin ((k 0).unop.len + 1)) :
    (id (((nerveN N).map (fromZero k)).hom.hom (vtx N b)) :
      Fin ((k 0).unop.len + 1) →o Fin 2) i = b :=
  rfl

/-- Value check: `pointMap` at the vertex `1` of the nerve of `[1]` sends the point to the
vertex `1` (value `1 ≠ 0`); rules out a constant map at another (default) point.
Catalogue: qt-def-connected-0-connected-n-fold-segal-space. -/
theorem pointMap_vtx_one :
    (id ((pointMap (vtx 0 1)).hom.hom PUnit.unit) : Fin 1 →o Fin 2) 0 = 1 :=
  rfl

/-- Every vertex of the degenerate image of `x` is `x`. -/
theorem map_vertex_degen {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{0})
    (x : X.obj fun _ => op ⦋0⦌) (k : Fin m → SimplexCategoryᵒᵖ)
    (v : (insertCoordinate 0).obj (op ⦋0⦌, k) ⟶ fun _ => op ⦋0⦌) :
    (X.map v).hom.hom (degen X x k) = x := by
  have h : X.map (fromZero _) ≫ X.map v = 𝟙 _ := by
    rw [← X.map_comp, fromZero_comp, fromZero_zero, X.map_id]
  exact congrArg (fun g => g.hom.hom x) h

/-- The degenerate images form the constant diagram `{x} → X_{0,•,…,•}`: they are carried to each
other by every structure map. -/
theorem map_degen {m : ℕ} (X : NFoldSimplicialObject (m + 1) DeltaGenerated.{0})
    (x : X.obj fun _ => op ⦋0⦌) {k k' : Fin m → SimplexCategoryᵒᵖ} (φ : k ⟶ k') :
    ((level X 0).map φ).hom.hom (degen X x k) = degen X x k' := by
  have h : X.map (fromZero _) ≫ (level X 0).map φ = X.map (fromZero _) :=
    (X.map_comp _ _).symm.trans (congrArg X.map (fromZero_comp _))
  exact congrArg (fun g => g.hom.hom x) h

/-- The degenerate images of two different points differ: in the constant diagram at two points
the point itself is kept. -/
theorem degen_ne_degen (k : Fin 1 → SimplexCategoryᵒᵖ) :
    degen ((Functor.const _).obj (TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Bool))) true k ≠
      degen ((Functor.const _).obj (TopCat.toDeltaGenerated.obj (TopCat.discrete.obj Bool))) false
        k :=
  fun h => Bool.noConfusion (show true = false from h)

end LoopingSanity
