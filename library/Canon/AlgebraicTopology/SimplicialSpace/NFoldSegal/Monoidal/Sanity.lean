import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Monoidal

open CategoryTheory Limits Opposite Simplicial SimplexCategory unitInterval Topology
open CategoryTheory.NFoldSimplicialObject

namespace MonoidalSanity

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

/-- In a discrete space every path is constant. -/
theorem eq_of_joined_of_discrete {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y] (a b : Y)
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have := PreconnectedSpace.constant (Y := Y) (α := I) inferInstance γ.continuous (x := 0) (y := 1)
  simpa using this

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

/-- The map of n-fold simplicial spaces to the point. -/
def toPtN (N : ℕ) (Z : NFoldSimplicialObject N DeltaGenerated.{0}) : Z ⟶ ptN N where
  app k := toPoint (Z.obj k)
  naturality _ _ _ := rfl

/-- The constant point is an n-fold Segal space. -/
theorem isSegalSpace_ptN (n : ℕ) : NFoldSimplicialObject.IsSegalSpace (ptN n) := by
  unfold NFoldSimplicialObject.IsSegalSpace
  refine ⟨fun p k m => ?_, fun p k k' => ?_⟩
  · exact weq_of_subsingleton _ (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
      (fun a b => Subtype.ext (Prod.ext (funext fun _ => Subsingleton.elim (α := PUnit) _ _)
        (funext fun _ => ContinuousMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)))
      PUnit.unit
  · exact weq_id pt

/-- The constant point is m-hybrid whenever `n ≤ m` (no completeness condition applies). -/
theorem isHybrid_ptN (N m : ℕ) (h : N ≤ m) : IsHybrid m (ptN N) :=
  ⟨isSegalSpace_ptN N, fun p hp => (Nat.lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le p.isLt h)
    hp)).elim, fun _ _ _ => ⟨fun _ _ _ => inferInstanceAs (IsIso (𝟙 pt)),
      fun _ => inferInstanceAs (DiscreteTopology PUnit)⟩⟩

/-- The constant point is connected. -/
theorem isConnectedSegalSpace_ptN (N : ℕ) : IsConnectedSegalSpace (ptN (N + 1)) PUnit.unit :=
  ⟨isSegalSpace_ptN _, fun _ => weq_of_subsingleton _
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _) PUnit.unit⟩

/-- The constant point is j-connected for every `j`. -/
theorem isJConnectedSegalSpace_ptN (N : ℕ) (j : Fin (N + 1)) :
    IsJConnectedSegalSpace j (ptN (N + 1)) :=
  ⟨isSegalSpace_ptN _, PUnit.unit, fun _ => weq_of_subsingleton _
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _) PUnit.unit⟩

/-- `Hom_Y(a, b)_k` has at most one point when every level of `Y` does. -/
theorem homSpace_eq_of_subsingleton {M : ℕ} (Y : NFoldSimplicialObject (M + 1) DeltaGenerated.{0})
    (a b : Y.obj fun _ => op ⦋0⦌) (k : Fin M → SimplexCategoryᵒᵖ)
    (h : ∀ t (u v : Y.obj t), u = v) (p q : homSpace Y a b k) : p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => h _ _ _)
    (Prod.ext (h _ _ _) (ContinuousMap.ext fun _ => h _ _ _)))

/-- The looping of the constant point is levelwise weakly contractible. -/
theorem looping_ptN (N : ℕ) (k : Fin N → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences
      (toPoint ((looping (ptN (N + 1)) PUnit.unit).obj k)) :=
  weq_of_subsingleton _ (fun u v => homSpace_eq_of_subsingleton (ptN (N + 1)) _ _ _
      (fun _ _ _ => Subsingleton.elim (α := PUnit) _ _) u v)
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _)
    (⟨(ContinuousMap.const _ PUnit.unit, PUnit.unit, ContinuousMap.const _ PUnit.unit),
      rfl, rfl, rfl, rfl⟩ : homSpace (ptN (N + 1)) PUnit.unit PUnit.unit k)

/-- The nerve of `[1] = {0 < 1}`. -/
abbrev intervalSS : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Fin (k.unop.len + 1) →o Fin 2
    map := fun f => TypeCat.ofHom fun v => v.comp f.unop.toOrderHom
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The relation on `Fin (n + 1) →o Fin 2` that identifies the two constant maps. -/
def circleSetoid (n : ℕ) : Setoid (Fin (n + 1) →o Fin 2) where
  r f g := f = g ∨ ((∀ i, f i = f 0) ∧ ∀ i, g i = g 0)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) fun h => Or.inr h.symm,
      fun h₁ h₂ => ?_⟩
    rcases h₁ with rfl | ⟨hf, hg⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨-, hh⟩
      · exact Or.inr ⟨hf, hg⟩
      · exact Or.inr ⟨hf, hh⟩

/-- The simplicial circle `Δ[1]/∂Δ[1]`, the nerve of `[1]` with its two vertices (the two
constant simplices in each degree) identified; `X_0` is a point and `X_n` has `n + 1` elements. -/
abbrev circleSS : SimplexCategoryᵒᵖ ⥤ Type :=
  { obj := fun k => Quotient (circleSetoid k.unop.len)
    map := fun θ => TypeCat.ofHom (Quotient.map (fun v => v.comp θ.unop.toOrderHom) fun f g h => by
      rcases h with rfl | ⟨hf, hg⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨fun i => (hf _).trans (hf _).symm, fun i => (hg _).trans (hg _).symm⟩)
    map_id := fun _ => by
      ext q
      induction q using Quotient.inductionOn
      rfl
    map_comp := fun _ _ => by
      ext q
      induction q using Quotient.inductionOn
      rfl }

/-- The discrete nerve of `[1]` in the first direction, `X_{a,•} = N([1])_a`. -/
abbrev nerveN (N : ℕ) : NFoldSimplicialObject (N + 1) DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ intervalSS ⋙ TopCat.discrete ⋙ TopCat.toDeltaGenerated

/-- The nerve of `[1]`, whose objects form two points, is not connected at any object. -/
theorem not_isConnectedSegalSpace_nerve (x : (nerveN 0).obj fun _ => op ⦋0⦌) :
    ¬ IsConnectedSegalSpace (nerveN 0) x := by
  intro h
  have hs := surjective_of_weq _ (fun a b hab => eq_of_joined_discrete (Y := Fin 1 →o Fin 2)
    a b hab) (h.2 fun i => i.elim0)
  obtain ⟨u, hu⟩ := hs (OrderHom.const (Fin 1) (0 : Fin 2) : Fin 1 →o Fin 2)
  obtain ⟨w, hw⟩ := hs (OrderHom.const (Fin 1) (1 : Fin 2) : Fin 1 →o Fin 2)
  have e := congrArg (fun v : Fin 1 →o Fin 2 => v 0) (hu.symm.trans hw)
  exact absurd e (by decide)

/-- The group `ℤ/2`, written multiplicatively. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- The discrete nerve of `B(ℤ/2)` in the first direction, `X_{a,•} = N(B(ℤ/2))_a`. -/
abbrev bz2N (N : ℕ) : NFoldSimplicialObject (N + 1) DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ nerve (SingleObj Z2) ⋙ TopCat.discrete ⋙
    TopCat.toDeltaGenerated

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

/-- 0-connectedness is connectedness at some object. -/
theorem isJConnectedSegalSpace_iff_of_val_eq_zero {M : ℕ}
    (X : NFoldSimplicialObject (M + 1) DeltaGenerated.{0}) (j : Fin (M + 1)) (hj : j.val = 0) :
    IsJConnectedSegalSpace j X ↔ ∃ x, IsConnectedSegalSpace X x := by
  obtain rfl : j = 0 := Fin.ext (by simp [hj])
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

/-- The point, levelwise `*`, is a monoidal complete 0-fold Segal space (the delooping of
the trivial monoidal space). -/
theorem isMonoidalCompleteDelooping_ptN : IsMonoidalCompleteDelooping (ptN 1) PUnit.unit :=
  ⟨isHybrid_ptN 1 1 le_rfl, isConnectedSegalSpace_ptN 0⟩

/-- Test (non-instance): the nerve of `[1]`, with two non-equivalent objects, is not a monoidal
complete Segal space at any object. -/
theorem not_isMonoidalCompleteDelooping_nerve (x : (nerveN 0).obj fun _ => op ⦋0⦌) :
    ¬ IsMonoidalCompleteDelooping (nerveN 0) x := fun h =>
  not_isConnectedSegalSpace_nerve x h.2

/-- Characterisation: in a monoidal complete delooping `Y`, `Y_{0,k}` is a single point for
every `k` (discrete by 1-hybridness, weakly contractible by connectedness). -/
theorem eq_of_isMonoidalCompleteDelooping {N : ℕ}
    (Y : NFoldSimplicialObject (N + 1) DeltaGenerated.{0}) (y : Y.obj fun _ => op ⦋0⦌)
    (h : IsMonoidalCompleteDelooping Y y) (k : Fin N → SimplexCategoryᵒᵖ)
    (a b : (level Y 0).obj k) : a = b := by
  have hd : DiscreteTopology (Y.obj ((insertCoordinate 0).obj (op ⦋0⦌, k))) := by
    have e := globSlice_zero_index (Fin.cons (op ⦋0⦌) k)
    rw [Fin.tail_cons] at e
    have hs := ((h.1.2.2 0 (by simp)) (fun _ => op ⦋1⦌)).2 (Fin.cons (op ⦋0⦌) k)
    exact Eq.subst (motive := fun t => DiscreteTopology (Y.obj t)) e hs
  have hs := surjective_of_weq (pointMap (degen Y y k))
    (fun u v huv => @eq_of_joined_of_discrete _ _ hd u v huv) (h.2.2 k)
  obtain ⟨_, ha⟩ := hs a
  obtain ⟨_, hb⟩ := hs b
  exact ha.symm.trans hb

/-- For `m = 0` a monoidal m-hybrid delooping is a monoidal complete delooping. -/
theorem isMonoidalHybridDelooping_zero_iff {N : ℕ}
    (Y : NFoldSimplicialObject (N + 1) DeltaGenerated.{0}) (y : Y.obj fun _ => op ⦋0⦌) :
    IsMonoidalHybridDelooping 0 Y y ↔ IsMonoidalCompleteDelooping Y y :=
  Iff.rfl

/-- Degenerate: the point is a monoidal m-hybrid N-fold Segal space whenever `N ≤ m`. -/
theorem isMonoidalHybridDelooping_ptN (N m : ℕ) (h : N ≤ m) :
    IsMonoidalHybridDelooping m (ptN (N + 1)) PUnit.unit :=
  ⟨isHybrid_ptN (N + 1) (m + 1) (by omega), isConnectedSegalSpace_ptN N⟩

/-- Non-instance: the nerve of `[1]` is not a monoidal m-hybrid delooping at any object. -/
theorem not_isMonoidalHybridDelooping_nerve (m : ℕ) (x : (nerveN 0).obj fun _ => op ⦋0⦌) :
    ¬ IsMonoidalHybridDelooping m (nerveN 0) x := fun h =>
  not_isConnectedSegalSpace_nerve x h.2

/-- Degenerate: the point is a monoidal N-fold Segal space for every `N`. -/
theorem isMonoidalDelooping_ptN (N : ℕ) : IsMonoidalDelooping (ptN (N + 1)) PUnit.unit :=
  isConnectedSegalSpace_ptN N

/-- Non-instance: the nerve of `[1]` (two objects) is not a monoidal delooping at any object. -/
theorem not_isMonoidalDelooping_nerve (x : (nerveN 0).obj fun _ => op ⦋0⦌) :
    ¬ IsMonoidalDelooping (nerveN 0) x :=
  not_isConnectedSegalSpace_nerve x

/-- Characterisation: in a monoidal delooping at `y`, every object of `Y_{0,k}` lies in the path
component of `y` (the space of objects is connected). -/
theorem joined_of_isMonoidalDelooping {N : ℕ}
    (Y : NFoldSimplicialObject (N + 1) DeltaGenerated.{0}) (y : Y.obj fun _ => op ⦋0⦌)
    (h : IsMonoidalDelooping Y y) (k : Fin N → SimplexCategoryᵒᵖ) (a : (level Y 0).obj k) :
    Joined (degen Y y k) a := by
  obtain ⟨c, hc⟩ := (h.2 k).1.2 (.mk a)
  induction c with | mk c => ?_
  exact Quotient.exact hc

/-- `k = 1` recovers monoidal m-hybrid deloopings (0-connected is connected). -/
theorem isKMonoidalHybridDelooping_one_iff {N : ℕ} (m : ℕ)
    (Y : NFoldSimplicialObject (N + 1) DeltaGenerated.{0}) :
    IsKMonoidalHybridDelooping (n := N) 1 m Y ↔ ∃ y, IsMonoidalHybridDelooping m Y y := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (isJConnectedSegalSpace_iff_of_val_eq_zero Y _ rfl).1 h.2
    exact ⟨y, h.1, hy⟩
  · rintro ⟨y, hh, hy⟩
    exact And.intro hh ((isJConnectedSegalSpace_iff_of_val_eq_zero Y _ rfl).2 ⟨y, hy⟩)

/-- Degenerate: the point is a k-monoidal m-hybrid N-fold Segal space whenever `N ≤ m`. -/
theorem isKMonoidalHybridDelooping_ptN (N k m : ℕ) (h : N ≤ m) :
    IsKMonoidalHybridDelooping (n := N) k m (ptN (N + k)) := by
  cases k with
  | zero => exact isHybrid_ptN N m h
  | succ k =>
    exact And.intro (isHybrid_ptN (N + (k + 1)) (m + (k + 1)) (by omega))
      (isJConnectedSegalSpace_ptN (N + k) _)

/-- Non-instance: the 2-fold discrete nerve of `B(ℤ/2)` is not 2-monoidal: it has one object, but
`X_{1,0}` has the two points `1, g ∈ ℤ/2`, so it is not 1-connected. -/
theorem not_isKMonoidalHybridDelooping_two_bz2 (m : ℕ) :
    ¬ IsKMonoidalHybridDelooping (n := 0) 2 m (bz2N 1) := by
  rintro ⟨-, -, x, hx⟩
  have hs := surjective_of_weq _ (fun a b hab =>
    eq_of_joined_discrete (Y := ComposableArrows (SingleObj Z2) 1) a b hab) (hx fun _ => op ⦋0⦌)
  obtain ⟨u, hu⟩ := hs (ComposableArrows.mk₁ (C := SingleObj Z2) (X₀ := SingleObj.star Z2)
      (X₁ := SingleObj.star Z2) (1 : Z2))
  obtain ⟨w, hw⟩ := hs (ComposableArrows.mk₁ (C := SingleObj Z2) (X₀ := SingleObj.star Z2)
      (X₁ := SingleObj.star Z2) (Multiplicative.ofAdd 1 : Z2))
  have e : (1 : Z2) = Multiplicative.ofAdd 1 :=
    congrArg (fun F : ComposableArrows (SingleObj Z2) 1 => (F.hom : Z2)) (hu.symm.trans hw)
  exact absurd e (by decide)

/-- Example: the constant simplicial object at the terminal object of `C` is a weak monoid
(weak equivalences the isomorphisms). -/
theorem isWeakMonoid_const_terminal (C : Type*) [Category C] [HasFiniteProducts C] :
    SimplicialObject.IsWeakMonoid (MorphismProperty.isomorphisms C)
      ((Functor.const _).obj (⊤_ C)) := fun _ =>
  ⟨⟨terminal.from _, terminal.hom_ext _ _, Pi.hom_ext _ _ fun _ => terminal.hom_ext _ _⟩⟩

/-- Characterisation: a weak monoid (weak equivalences the isomorphisms) has a terminal object of
objects `X₀` (the Segal map for `n = 0`). -/
theorem isTerminal_of_isWeakMonoid {C : Type*} [Category C] [HasFiniteProducts C]
    (X : SimplicialObject C)
    (h : SimplicialObject.IsWeakMonoid (MorphismProperty.isomorphisms C) X) :
    Nonempty (IsTerminal (X _⦋0⦌)) := by
  have : IsIso (Pi.lift fun i : Fin 0 => X.map (mkOfSucc i).op) := h 0
  refine ⟨IsTerminal.ofUniqueHom (fun Z => Pi.lift (f := fun _ : Fin 0 => X _⦋1⦌)
    (fun i => i.elim0) ≫ inv (Pi.lift fun i : Fin 0 => X.map (mkOfSucc i).op)) fun Z g => ?_⟩
  rw [← cancel_mono (Pi.lift fun i : Fin 0 => X.map (mkOfSucc i).op)]
  exact Pi.hom_ext _ _ fun i => i.elim0

/-- Non-instance: the nerve of `[1]`, with two vertices, is not a weak monoid in sets. -/
theorem not_isWeakMonoid_intervalSS :
    ¬ SimplicialObject.IsWeakMonoid (MorphismProperty.isomorphisms Type) intervalSS := by
  intro h
  obtain ⟨t⟩ := isTerminal_of_isWeakMonoid intervalSS h
  have e := congrArg (fun g : PUnit ⟶ intervalSS _⦋0⦌ => (g PUnit.unit) 0)
    (t.hom_ext (TypeCat.ofHom fun _ => (OrderHom.const (Fin 1) (0 : Fin 2) : Fin 1 →o Fin 2))
      (TypeCat.ofHom fun _ => (OrderHom.const (Fin 1) (1 : Fin 2) : Fin 1 →o Fin 2)))
  have e' : (0 : Fin 2) = 1 := e
  exact absurd e' (by decide)

/-- Test (non-instance): the simplicial circle `Δ[1]/∂Δ[1]` is not a weak monoid in sets. Its
`X_0` is a point and its `n = 1` Segal map is the identity, but the `n = 2` Segal map
`X_2 → X_1 × X_1` (three elements against four) misses the pair `(s₁, s₁)` of the
nondegenerate 1-simplex `s₁`. -/
theorem not_isWeakMonoid_circleSS :
    ¬ SimplicialObject.IsWeakMonoid (MorphismProperty.isomorphisms Type) circleSS := by
  intro h
  have : IsIso (Pi.lift fun i : Fin 2 => circleSS.map (mkOfSucc i).op) := h 2
  let s₁ : circleSS _⦋1⦌ := Quotient.mk _ (OrderHom.id : Fin 2 →o Fin 2)
  let g : PUnit ⟶ circleSS _⦋2⦌ := Pi.lift (fun _ : Fin 2 => TypeCat.ofHom fun _ => s₁) ≫
    inv (Pi.lift fun i : Fin 2 => circleSS.map (mkOfSucc i).op)
  have hg (i : Fin 2) : circleSS.map (mkOfSucc i).op (g PUnit.unit) = s₁ := by
    have e : g ≫ circleSS.map (mkOfSucc i).op = TypeCat.ofHom fun _ => s₁ := by
      rw [← Pi.lift_π (fun i : Fin 2 => circleSS.map (mkOfSucc i).op) i, Category.assoc,
        IsIso.inv_hom_id_assoc, Pi.lift_π]
    exact congrArg (fun k : PUnit ⟶ circleSS _⦋1⦌ => k PUnit.unit) e
  induction hx : g PUnit.unit using Quotient.inductionOn with | h f => ?_
  have edge (i : Fin 2) : (f.comp (mkOfSucc i).toOrderHom : Fin 2 →o Fin 2) = OrderHom.id := by
    have e := Quotient.exact (hx ▸ hg i)
    rcases e with e | ⟨-, hc⟩
    · exact e
    · exact absurd (hc 1) (by decide)
  have e₀ : f 1 = 1 := congrArg (fun v : Fin 2 →o Fin 2 => v 1) (edge 0)
  have e₁ : f 1 = 0 := congrArg (fun v : Fin 2 →o Fin 2 => v 0) (edge 1)
  exact absurd (e₀.symm.trans e₁) (by decide)

/-- Degenerate: every n-fold simplicial space carries a (unique, empty) 0-monoidal structure. -/
theorem nonempty_kMonoidalStructure_zero {N : ℕ} (X : NFoldSimplicialObject N DeltaGenerated.{0}) :
    Nonempty (KMonoidalStructure 0 X) :=
  ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun h => absurd h (Nat.lt_irrefl 0),
    fun _ h => absurd h (by omega)⟩⟩

/-- The point carries a 1-monoidal structure, with delooping the point `ptN 1` and
`* ≃ Ω_* (ptN 1)` in `Ho`. -/
theorem nonempty_kMonoidalStructure_one_ptN : Nonempty (KMonoidalStructure 1 (ptN 0)) :=
  ⟨{ delooping := fun i => ptN (0 + i.val + 1)
     basepoint := fun _ => PUnit.unit
     isMonoidal := fun i => isMonoidalHybridDelooping_ptN (0 + i.val) i.val (by omega)
     loopingIso := fun _ => (Localization.isoOfHom (levelwiseWeakEquivalences 0).Q
       (levelwiseWeakEquivalences 0) (toPtN 0 (looping (ptN 1) PUnit.unit))
       (fun k => looping_ptN 0 k)).symm
     loopingIsoSucc := fun _ h => absurd h (by omega) }⟩

/-- Characterisation: in a 2-monoidal structure the top of the tower is linked,
`X^(1) ≃ Ω_* X^(2)` in `Ho`. -/
theorem nonempty_loopingIsoSucc_two {N : ℕ} (X : NFoldSimplicialObject N DeltaGenerated.{0})
    (s : KMonoidalStructure 2 X) :
    Nonempty ((levelwiseWeakEquivalences (N + 0 + 1)).Q.obj (s.delooping 0) ≅
      (levelwiseWeakEquivalences (N + 0 + 1)).Q.obj (looping (s.delooping 1) (s.basepoint 1))) :=
  ⟨s.loopingIsoSucc 0 (by omega)⟩

/-- The monoid `(ℕ, +)`, written multiplicatively. -/
abbrev Nm : Type := Multiplicative ℕ

/-- A discrete space is Delta-generated (its topology is the finest one). -/
theorem generatedBy_discrete (A : Type) :
    TopCat.generatedBy (fun n => Fin n → ℝ) (TopCat.discrete.obj A) :=
  have : DiscreteTopology (TopCat.discrete.obj A) := ⟨rfl⟩
  (IsGeneratedBy.iff_le_generatedBy (X := fun n => Fin n → ℝ)).2
    (DiscreteTopology.eq_bot.le.trans bot_le)

/-- The discrete nerve of `Bℕ`, levelwise `ℕ^k` with the discrete topology, as a
simplicial Delta-generated space. -/
abbrev bnSS : SimplexCategoryᵒᵖ ⥤ DeltaGenerated.{0} :=
  ObjectProperty.lift (TopCat.generatedBy fun n => Fin n → ℝ)
    (nerve (SingleObj Nm) ⋙ TopCat.discrete) fun _ => generatedBy_discrete _

/-- `N(Bℕ)` in the first direction of an (N+1)-fold simplicial space. -/
abbrev bnNg (N : ℕ) : NFoldSimplicialObject (N + 1) DeltaGenerated.{0} :=
  Pi.eval (fun _ => SimplexCategoryᵒᵖ) 0 ⋙ bnSS

/-- The discrete nerve of `Bℕ` as a 1-fold simplicial space. -/
abbrev bnN : NFoldSimplicialObject 1 DeltaGenerated.{0} := bnNg 0

/-- `bnN` read as a simplicial space in `TopCat`. -/
abbrev bnTop : SimplicialObject TopCat.{0} :=
  Functor.pi' (fun _ => 𝟭 _) ⋙ bnN ⋙ DeltaGenerated.deltaGeneratedToTop

/-- A `k`-simplex of `N(Bℕ)` as a string of `k` composable arrows of `Bℕ`. -/
def sv {k : ℕ} (v : bnTop _⦋k⦌) : ComposableArrows (SingleObj Nm) k := v

/-- Every level of `bnTop` is discrete. -/
theorem discreteTopology_bnTop (k : SimplexCategoryᵒᵖ) : DiscreteTopology (bnTop.obj k) := ⟨rfl⟩

/-- Every path in a level of `bnTop` is constant. -/
theorem bnTop_joined {k : ℕ} (a b : bnTop _⦋k⦌) (h : Joined a b) : a = b :=
  have := discreteTopology_bnTop (op ⦋k⦌)
  eq_of_joined_of_discrete a b h

/-- `Bℕ` has one object. -/
theorem singleObj_eq (a b : SingleObj Nm) : a = b := Subsingleton.elim a b

/-- A 0-simplex of `N(Bℕ)` is the object `*`: all are equal. -/
theorem cArr0_eq (a b : ComposableArrows (SingleObj Nm) 0) : a = b :=
  ComposableArrows.ext₀ (singleObj_eq _ _)

/-- A 1-simplex of `N(Bℕ)` is determined by its arrow. -/
theorem cArr1_ext {f g : ComposableArrows (SingleObj Nm) 1} (h : f.hom = g.hom) : f = g :=
  ComposableArrows.ext₁ (singleObj_eq _ _) (singleObj_eq _ _)
    ((conj_eqToHom_iff_heq _ _ (singleObj_eq _ _) (singleObj_eq _ _)).2 (heq_of_eq h))

/-- A simplex of `N(Bℕ)` is determined by its successive arrows. -/
theorem cArr_ext {m : ℕ} {s s' : ComposableArrows (SingleObj Nm) m}
    (h : ∀ (i : ℕ) (hi : i < m), s.map' i (i + 1) = s'.map' i (i + 1)) : s = s' :=
  ComposableArrows.ext (fun _ => singleObj_eq _ _) fun i hi =>
    (conj_eqToHom_iff_heq _ _ (singleObj_eq _ _) (singleObj_eq _ _)).2 (heq_of_eq (h i hi))

/-- The `i`-th spine edge of a simplex `s` is its arrow `s.map' i (i + 1)`. -/
theorem sv_spine {m : ℕ} (s : bnTop _⦋m + 1⦌) (i : Fin (m + 1)) :
    (sv (bnTop.map (mkOfSucc i).op s)).hom = (sv s).map' i (i + 1) := rfl

/-- In the Delta-generated coreflection of a space whose paths are constant, every path
is constant. -/
theorem eq_of_joined_coreflect {T : TopCat.{0}} (hT : ∀ a b : T, Joined a b → a = b)
    (a b : TopCat.toDeltaGenerated.obj T) (h : Joined a b) : a = b :=
  hT a b (h.map (DeltaGenerated.coreflectorAdjunction.counit.app T).hom.continuous)

/-- The discrete nerve of `Bℕ` is a Segal space: the Segal map
`X_{m+1} = ℕ^{m+1} → X_1 ×ʰ_{X_0} ⋯ ×ʰ_{X_0} X_1` is a bijection (`X_0 = *`, so the paths carry
nothing) onto a space whose paths are constant. -/
theorem isSegalSpace_bnTop : bnTop.IsSegalSpace := by
  intro m
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => ?_) ⟨fun s s' h => ?_, ?_⟩
  · exact Subtype.ext (Prod.ext (funext fun i => bnTop_joined _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
        ContinuousMap.ext fun t => cArr0_eq _ _))
  · have he : ∀ i : Fin (m + 1), bnTop.map (mkOfSucc i).op s = bnTop.map (mkOfSucc i).op s' :=
      fun i => congrFun (congrArg Prod.fst (congrArg Subtype.val h)) i
    exact cArr_ext (s := sv s) (s' := sv s') fun i hi => (sv_spine s ⟨i, hi⟩).symm.trans
      ((congrArg (fun v : bnTop _⦋1⦌ => ((sv v).hom : Nm)) (he ⟨i, hi⟩)).trans
        (sv_spine s' ⟨i, hi⟩))
  · rintro ⟨⟨e, γ⟩, -⟩
    let s : bnTop _⦋m + 1⦌ := (ComposableArrows.mkOfObjOfMapSucc (n := m + 1)
      (fun _ => SingleObj.star Nm) (fun i => (sv (e i)).hom) :
        ComposableArrows (SingleObj Nm) (m + 1))
    refine ⟨s, Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i =>
      ContinuousMap.ext fun t => cArr0_eq _ _))⟩
    exact cArr1_ext (f := sv (bnTop.map (mkOfSucc i).op s)) (g := sv (e i))
      ((sv_spine s i).trans (ComposableArrows.mkOfObjOfMapSucc_map_succ
        (fun _ => SingleObj.star Nm) (fun i => (sv (e i)).hom) i.val i.isLt))

/-- For `n = 1` every slice functor is the identity coordinate. -/
theorem pi'_one (p : Fin 1) (k : Fin 1 → SimplexCategoryᵒᵖ) :
    (Functor.pi' (fun j => if j = p then 𝟭 _ else (Functor.const _).obj (k j)) :
      SimplexCategoryᵒᵖ ⥤ (Fin 1 → SimplexCategoryᵒᵖ)) = Functor.pi' (fun _ => 𝟭 _) := by
  congr 1
  funext j
  rw [if_pos (Subsingleton.elim j p)]

/-- For `n = 1` the glob slice is constant at `[0]`. -/
theorem pi'_glob_one (p : Fin 1) (k : Fin 1 → SimplexCategoryᵒᵖ) :
    (Functor.pi' (fun j => if j < p then (Functor.const _).obj (k j) else if j = p then
      (Functor.const _).obj (op ⦋0⦌) else Pi.eval (fun _ => SimplexCategoryᵒᵖ) j) :
      (Fin 1 → SimplexCategoryᵒᵖ) ⥤ (Fin 1 → SimplexCategoryᵒᵖ)) =
    Functor.pi' (fun _ => (Functor.const _).obj (op ⦋0⦌)) := by
  congr 1
  funext j
  rw [if_neg (by rw [Subsingleton.elim j p]; exact lt_irrefl p), if_pos (Subsingleton.elim j p)]

/-- For `n = 1`, `X_{0}` as a constant 1-fold simplicial space. -/
theorem globSlice_one (p : Fin 1) (k : Fin 1 → SimplexCategoryᵒᵖ)
    (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    globSlice p k X = Functor.pi' (fun _ => (Functor.const _).obj (op ⦋0⦌)) ⋙ X :=
  congrArg (fun F => F ⋙ X) (pi'_glob_one p k)

/-- For `n = 1` the globularity condition holds (the 0-fold space `X_0`). -/
theorem glob_one (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) (p : Fin 1)
    (k : Fin 1 → SimplexCategoryᵒᵖ) : ∀ l, DeltaGenerated.weakHomotopyEquivalences
      ((globSlice p k X).map (fun j => (const (l j).unop ⦋0⦌ 0).op : (fun _ => op ⦋0⦌) ⟶ l)) := by
  rw [globSlice_one]
  intro k'
  show DeltaGenerated.weakHomotopyEquivalences (X.map (𝟙 (fun _ => op ⦋0⦌)))
  rw [X.map_id]
  exact weq_id _

/-- For `n = 1` a 1-fold Segal space is a Segal space. -/
theorem isSegalSpace_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    IsSegalSpace X ↔ SimplicialObject.IsSegalSpace
      (Functor.pi' (fun _ => 𝟭 _) ⋙ X ⋙ DeltaGenerated.deltaGeneratedToTop) := by
  unfold IsSegalSpace
  simp only [pi'_one]
  exact ⟨fun h => h.1 0 (fun _ => op ⦋0⦌), fun h => ⟨fun _ _ => h, glob_one X⟩⟩

/-- For `n = 1`, (SC_1) says exactly that the space `X_0` is discrete. -/
theorem satisfiesSC_one_iff (X : NFoldSimplicialObject 1 DeltaGenerated.{0}) :
    SatisfiesSC 0 X ↔ DiscreteTopology (X.obj fun _ => op ⦋0⦌) := by
  constructor
  · intro h
    have := (h (fun _ => op ⦋0⦌)).2 (fun _ => op ⦋0⦌)
    rw [globSlice_one] at this
    exact this
  · intro h k
    rw [globSlice_one]
    refine ⟨fun a b φ => ?_, fun _ => h⟩
    show IsIso (X.map (𝟙 (fun _ => op ⦋0⦌)))
    rw [X.map_id]
    infer_instance

/-- `N(Bℕ)` is a 1-fold Segal space. -/
theorem isSegalSpace_bnN : IsSegalSpace bnN := (isSegalSpace_one_iff bnN).2 isSegalSpace_bnTop

/-- `N(Bℕ)` is 1-hybrid: a Segal space with a discrete (one-point) space of objects; no
completeness condition applies to a 1-fold space. -/
theorem isHybrid_one_bnN : IsHybrid 1 bnN :=
  ⟨isSegalSpace_bnN, fun p hp => absurd hp (not_le.2 p.isLt), fun p _ => by
    obtain rfl : p = 0 := Subsingleton.elim _ _
    exact (satisfiesSC_one_iff bnN).2 ⟨rfl⟩⟩

/-- The object `* ∈ N(Bℕ)_{0,…,0}`. -/
def bnStar (N : ℕ) : (bnNg N).obj fun _ => op ⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star Nm)

/-- `N(Bℕ)` is connected at `*`: `X_0` is a single point. -/
theorem isConnectedSegalSpace_bnN : IsConnectedSegalSpace bnN (bnStar 0) :=
  ⟨isSegalSpace_bnN, fun _ => weq_of_subsingleton _
    (fun _ _ => Subsingleton.elim (α := PUnit) _ _) (fun a b => cArr0_eq a b) PUnit.unit⟩

/-- `N(Bℕ)` is a monoidal 0-hybrid (complete) delooping, Definition 3.14/3.17 at `m = 0`. -/
theorem isMonoidalHybridDelooping_bnN : IsMonoidalHybridDelooping 0 bnN (bnStar 0) :=
  ⟨isHybrid_one_bnN, isConnectedSegalSpace_bnN⟩

/-- `ℕ` with the discrete topology as a Delta-generated space. -/
abbrev natD : DeltaGenerated.{0} := ⟨TopCat.discrete.obj Nm, generatedBy_discrete Nm⟩

/-- The discrete space `ℕ` as a 0-fold simplicial space (a space): the carrier of the model. -/
def natSpace : NFoldSimplicialObject 0 DeltaGenerated.{0} := (Functor.const _).obj natD

/-- The edge `m : * → *` of `N(Bℕ)` as a point of `X_{1,k}`. -/
def bnEdge (k : Fin 0 → SimplexCategoryᵒᵖ) (m : Nm) : (level bnN 1).obj k :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star Nm) (X₁ := SingleObj.star Nm) m

/-- A point of `X_{1,k}` as an arrow of `Bℕ`, an element of `ℕ`. -/
def edgeVal {k : Fin 0 → SimplexCategoryᵒᵖ} (f : (level bnN 1).obj k) : Nm :=
  (show ComposableArrows (SingleObj Nm) 1 from f).hom

/-- Points of `X_{1,k}` are determined by their arrow. -/
theorem edge_ext {k : Fin 0 → SimplexCategoryᵒᵖ} {f g : (level bnN 1).obj k}
    (h : edgeVal f = edgeVal g) : f = g :=
  cArr1_ext (f := f) (g := g) h

/-- Every path in `X_{1,k}` (discrete) is constant. -/
theorem level_one_joined {k : Fin 0 → SimplexCategoryᵒᵖ} (a b : (level bnN 1).obj k)
    (h : Joined a b) : a = b :=
  have : DiscreteTopology ((level bnN 1).obj k) := ⟨rfl⟩
  eq_of_joined_of_discrete a b h

/-- The loop `(1_*, m, 1_*) ∈ Ω_*(N(Bℕ))_k` with edge `m`. -/
def bnLoop (k : Fin 0 → SimplexCategoryᵒᵖ) (m : Nm) : homSpace bnN (bnStar 0) (bnStar 0) k :=
  ⟨(ContinuousMap.const _ (degen bnN (bnStar 0) k), bnEdge k m,
    ContinuousMap.const _ (degen bnN (bnStar 0) k)), rfl, cArr0_eq _ _, cArr0_eq _ _, rfl⟩

/-- Two loops with the same edge are equal (`X_{0,k} = *`, so the paths carry nothing). -/
theorem bnHom_ext {k : Fin 0 → SimplexCategoryᵒᵖ} (p q : homSpace bnN (bnStar 0) (bnStar 0) k)
    (h : edgeVal p.1.2.1 = edgeVal q.1.2.1) : p = q :=
  Subtype.ext (Prod.ext (ContinuousMap.ext fun _ => cArr0_eq _ _)
    (Prod.ext (edge_ext h) (ContinuousMap.ext fun _ => cArr0_eq _ _)))

/-- `ℕ → Ω_*(N(Bℕ))_k`, `m ↦ (1_*, m, 1_*)`, continuous from the discrete space. -/
def natToLoopApp (k : Fin 0 → SimplexCategoryᵒᵖ) :
    natSpace.obj k ⟶ (looping bnN (bnStar 0)).obj k :=
  ObjectProperty.homMk (TopCat.ofHom ⟨fun m => bnLoop k m, continuous_bot⟩)

/-- The map `ℕ → Ω_*(N(Bℕ))` of 0-fold simplicial spaces. -/
def natToLoop : natSpace ⟶ looping bnN (bnStar 0) where
  app k := natToLoopApp k
  naturality k k' φ := by
    obtain rfl : k = k' := funext fun i => i.elim0
    obtain rfl : φ = 𝟙 k := funext fun i => i.elim0
    exact (congrArg (· ≫ natToLoopApp k) (natSpace.map_id k)).trans
      ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (natToLoopApp k ≫ ·) ((looping bnN (bnStar 0)).map_id k).symm)))

/-- `ℕ → Ω_*(N(Bℕ))_k` is a weak homotopy equivalence: a bijection onto a space whose
paths are constant (the edge of a loop varies in the discrete `X_{1,k}`). -/
theorem weq_natToLoop (k : Fin 0 → SimplexCategoryᵒᵖ) :
    DeltaGenerated.weakHomotopyEquivalences (natToLoop.app k) := by
  refine weq_of_bijective _ (eq_of_joined_coreflect fun a b ⟨γ⟩ => bnHom_ext a b
    (congrArg edgeVal (level_one_joined _ _
      (Joined.map ⟨γ⟩ (f := fun p => p.1.2.1) (by fun_prop))))) ⟨fun m m' h => ?_, fun p => ?_⟩
  · exact congrArg (fun p : homSpace bnN (bnStar 0) (bnStar 0) k => edgeVal p.1.2.1) h
  · exact ⟨edgeVal p.1.2.1, bnHom_ext _ _ rfl⟩

/-- Model: the discrete monoid `(ℕ, +)` as a monoidal space, Definition 3.25 with `k = 1` for
`X = ℕ` (`natSpace`, the set `ℕ` with the discrete topology as a 0-fold Segal space) and
`X^(1) = N(Bℕ)` (`bnN`, the discrete nerve of the one-object category of `(ℕ, +)`): `N(Bℕ)` is a
1-hybrid 1-fold Segal space connected at its object `*` (a monoidal 0-hybrid delooping), and
`ℕ ≃ Ω_*(N(Bℕ))` in `Ho` by the levelwise weak equivalence `m ↦ (1_*, m, 1_*)`. The tower has one
level, so the top link `X^(1) ≃ Ω X^(2)` is vacuous. Not the point: `ℕ` has two distinct points
(`bnLoop_ne`). -/
noncomputable def natKMonoidal : KMonoidalStructure 1 natSpace where
  delooping i := bnNg (0 + i.val)
  basepoint i := bnStar (0 + i.val)
  isMonoidal i := by
    obtain ⟨_ | n, hi⟩ := i
    · exact isMonoidalHybridDelooping_bnN
    · exact absurd hi (by omega)
  loopingIso _ := Localization.isoOfHom (levelwiseWeakEquivalences 0).Q
    (levelwiseWeakEquivalences 0) natToLoop fun k => weq_natToLoop k
  loopingIsoSucc _ h := absurd h (by omega)

/-- Test (Proposition 3.24, the other direction): the top of the tower, `N(Bℕ)`, is a
1-monoidal 0-hybrid (complete) 1-fold Segal space. -/
theorem isKMonoidalHybridDelooping_bnN : IsKMonoidalHybridDelooping (n := 0) 1 0 bnN :=
  (isKMonoidalHybridDelooping_one_iff 0 bnN).2 ⟨bnStar 0, isMonoidalHybridDelooping_bnN⟩

/-- Non-degeneracy: the loops with edges `0` and `1` of `(ℕ, +)` are distinct points of
`Ω_*(N(Bℕ))_k`, so the model is not the point. -/
theorem bnLoop_ne (k : Fin 0 → SimplexCategoryᵒᵖ) :
    bnLoop k 1 ≠ bnLoop k (Multiplicative.ofAdd 1) := fun h => by
  have e : (1 : Nm) = Multiplicative.ofAdd 1 :=
    congrArg (fun p : homSpace bnN (bnStar 0) (bnStar 0) k => edgeVal p.1.2.1) h
  exact absurd e (by decide)

/-- The delooping of the model is `N(Bℕ)`. -/
theorem natKMonoidal_delooping : natKMonoidal.delooping 0 = bnN := rfl

end MonoidalSanity
