import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Kernel

/-!
# Arrows of a homotopy fibre product over a discrete space

Let a square of Segal spaces be a homotopy pullback at every level over a simplicial space which
is levelwise equivalent to a constant discrete one.  Then the classes of arrows of its corner are
the pairs of classes of arrows of its two sides.

The route: the corner is the homotopy fibre of the product of the sides over a point of a
discrete space with two values, and the loops of a discrete space are trivial.

## Main results

* `HigherCat.Bridge.discreteSpace_arrow_ext`
* `HigherCat.Bridge.bijective_mapπ₀_pair`
* `HigherCat.Bridge.π₀_eq_of_discrete`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.Bridge

/-- The levelwise product of two Segal spaces is a Segal space. -/
theorem isSegalSpace_tensor {A B : SimplicialObject SSet.{u}} (hA : IsSegalSpace A)
    (hB : IsSegalSpace B) : IsSegalSpace (A ⊗ B) :=
  have := kanComplex_stdSimplex_zero.{u}
  (isSegalSpace_hoPullbackFunctor (toPoint A) (toPoint B) hA
    (isSegalSpace_const _) hB).of_iso (hoPullbackFunctorToPointIso A B)

/-- The constant simplicial space on a set. -/
abbrev discreteSpace (S : Type u) : SimplicialObject SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (discrete.obj S)

/-- The constant simplicial space on a set is a Segal space. -/
theorem isSegalSpace_discreteSpace (S : Type u) : IsSegalSpace (discreteSpace S) := by
  have := discrete_kanComplex S
  exact isSegalSpace_const _

/-- An arrow of a constant discrete space is determined by its source. -/
theorem discreteSpace_arrow_ext {S : Type u} {a b : HoArrow (discreteSpace S)}
    (h : a.src = b.src) : a = b := by
  obtain ⟨e, rfl⟩ :=
    HoArrow.exists_eq_ofEdge (X := discreteSpace S) (hasConstantPaths_discrete S) a
  obtain ⟨e', rfl⟩ :=
    HoArrow.exists_eq_ofEdge (X := discreteSpace S) (hasConstantPaths_discrete S) b
  obtain rfl : e = e' := h
  rfl

/-- A simplicial space with a levelwise equivalence to a constant discrete space has at most one
arrow between two points. -/
theorem arrow_ext_of_discrete {W : SimplicialObject SSet.{u}} {S : Type u}
    (s : W ⟶ discreteSpace S) (hW : IsSegalSpace W) (hs : ∀ n, IsWeakEquivalence (s.app n))
    {a b : HoArrow W} (h₁ : a.src = b.src) (h₂ : a.tgt = b.tgt) : a = b :=
  HoArrow.eq_of_map_eq s hW.kanComplex_obj (isSegalSpace_discreteSpace S).kanComplex_obj hs h₁ h₂
    (discreteSpace_arrow_ext (congrArg ((s.app (op ⦋0⦌)).app (op ⦋0⦌)) h₁))

/-- The point of truth of the discrete space of propositions. -/
noncomputable def truePoint : terminalSpace ⟶ discreteSpace (ULift.{u} Prop) where
  app _ := SSet.const (ULift.up True)
  naturality _ _ _ := rfl

/-- The equality of two points of a constant discrete space. -/
def discreteEq (S : Type u) : discreteSpace S ⊗ discreteSpace S ⟶
    discreteSpace (ULift.{u} Prop) where
  app _ := { app := fun _ => ↾fun x => ULift.up (x.1 = x.2) }

/-- The loops at a point of a constant discrete space are trivial. -/
theorem subsingleton_loops {S : Type u} (u₀ : terminalSpace ⟶ discreteSpace S) :
    Subsingleton (HoArrow (hoPullbackFunctor u₀ u₀)) := by
  let L := hoPullbackFunctor.lift (show 𝟙 _ ≫ u₀ = 𝟙 _ ≫ u₀ from rfl)
  have hI : ∀ n, IsIso (L.app n) := fun n =>
    isIso_hoPullback_lift_of_isPullback (hasConstantPaths_discrete S)
      (isPullback_of_forall_app (a := 𝟙 _) (b := 𝟙 _) (f := u₀.app n) (g := u₀.app n) rfl
        (fun j s t _ _ => point_obj_ext s t) fun j x y _ => ⟨x, rfl, point_obj_ext x y⟩)
  have hK : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hL : IsSegalSpace (hoPullbackFunctor u₀ u₀) :=
    isSegalSpace_hoPullbackFunctor u₀ u₀ (isSegalSpace_const _) (isSegalSpace_discreteSpace S)
      (isSegalSpace_const _)
  have hwe : ∀ n, IsWeakEquivalence (L.app n) := fun n =>
    @isWeakEquivalence_of_isIso _ _ _ (hI n)
  have hp : ∀ z : ((hoPullbackFunctor u₀ u₀) _⦋0⦌) _⦋0⦌,
      z = (L.app (op ⦋0⦌)).app (op ⦋0⦌) ((inv (L.app (op ⦋0⦌))).app (op ⦋0⦌) z) := fun z =>
    (congrArg (fun φ => φ.app (op ⦋0⦌) z) (IsIso.inv_hom_id (L.app (op ⦋0⦌)))).symm
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', -, -, rfl⟩ := HoArrow.exists_lift L (fun _ => hK) hL.kanComplex_obj hwe a
    (hp a.src) (hp a.tgt)
  obtain ⟨b', -, -, rfl⟩ := HoArrow.exists_lift L (fun _ => hK) hL.kanComplex_obj hwe b
    (hp b.src) (hp b.tgt)
  rw [subsingleton_terminalSpace_arrow.elim a' b']

/-- Over a homotopy fibre with trivial loops, an arrow is determined by its image. -/
theorem IsFibreOver.eq_of_map_eq {M E A : SimplicialObject SSet.{u}} {j : M ⟶ E} {p : E ⟶ A}
    {u₀ : terminalSpace ⟶ A} (h : IsFibreOver j p u₀)
    (hl : Subsingleton (HoArrow (hoPullbackFunctor u₀ u₀))) {γ γ' : HoArrow M}
    (hs : γ'.src = γ.src) (ht : γ'.tgt = γ.tgt) (hj : γ.map j = γ'.map j) : γ = γ' := by
  obtain ⟨δ, hδs, hδt, hδ₁, hδ₂⟩ := h.exists_pair hs ht hj
  have e : δ = γ.map h.diag := h.eq_of_split hδs hδt (by rw [hδ₁, h.map_diag_fst]) (hl.elim _ _)
  rw [← hδ₂, e, h.map_diag_snd]

/-- Over a base equivalent to a discrete space, the corner of a homotopy pullback of spaces is
weakly equivalent to the strict fibre product of the sides over the discrete space. -/
theorem isWeakEquivalence_pullback_lift_of_discrete {A B C D : SSet.{u}} [SSet.KanComplex A]
    [SSet.KanComplex B] [SSet.KanComplex C] {S : Type u} {a : D ⟶ A} {b : D ⟶ B} {f : A ⟶ C}
    {g : B ⟶ C} {s : C ⟶ discrete.obj S} (hs : IsWeakEquivalence s)
    (h : IsHomotopyPullback a b f g) :
    IsWeakEquivalence (Limits.pullback.lift (f := f ≫ s) (g := g ≫ s) a b
      (by rw [reassoc_of% h.w])) := by
  have := discrete_kanComplex S
  have sq := IsPullback.of_hasPullback (f ≫ s) (g ≫ s)
  refine IsWeakEquivalence.of_comp_right (@isWeakEquivalence_of_isIso _ _ _
    (isIso_hoPullback_lift_of_isPullback (hasConstantPaths_discrete S) sq)) ?_
  have e : Limits.pullback.lift (f := f ≫ s) (g := g ≫ s) a b (by rw [reassoc_of% h.w]) ≫
      hoPullback.lift sq.w = hoPullback.lift h.w ≫
        hoPullback.map (f := f) (g := g) (f' := f ≫ s) (g' := g ≫ s) (𝟙 _) (𝟙 _) s (by simp)
          (by simp) := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ ((Limits.pullback.lift_fst _ _ _).trans
      (Category.comp_id _).symm) ((Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)
  rw [e]
  exact h.isWeakEquivalence_lift.comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) hs _ _)

/-- Over a base equivalent to a discrete space, a component of the corner of a homotopy pullback
of spaces is determined by its two images. -/
theorem π₀_eq_of_discrete {A B C D : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex C] {S : Type u} {a : D ⟶ A} {b : D ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (s : C ⟶ discrete.obj S) (hs : IsWeakEquivalence s) (h : IsHomotopyPullback a b f g)
    {x y : D _⦋0⦌} (e₁ : SSet.π₀.mk (a.app (op ⦋0⦌) x) = SSet.π₀.mk (a.app (op ⦋0⦌) y))
    (e₂ : SSet.π₀.mk (b.app (op ⦋0⦌) x) = SSet.π₀.mk (b.app (op ⦋0⦌) y)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  obtain ⟨p⟩ := nonempty_edge_of_π₀_mk_eq _ e₁
  obtain ⟨q⟩ := nonempty_edge_of_π₀_mk_eq _ e₂
  let P := Limits.pullback (f ≫ s) (g ≫ s)
  have sq := IsPullback.of_hasPullback (f ≫ s) (g ≫ s)
  have hel := fun i => (Limits.Types.isPullback_iff _ _ _ _).1
    (sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj i))
  refine (isWeakEquivalence_pullback_lift_of_discrete hs h).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  set m : D ⟶ P := Limits.pullback.lift a b (by rw [reassoc_of% h.w])
  have hfst : m ≫ Limits.pullback.fst _ _ = a := Limits.pullback.lift_fst _ _ _
  have hsnd : m ≫ Limits.pullback.snd _ _ = b := Limits.pullback.lift_snd _ _ _
  -- the two edges have one image in the discrete space
  have hd : ∀ {z w : A _⦋0⦌} (r : SSet.Edge z w), (f ≫ s).app (op ⦋1⦌) r.edge =
      (f ≫ s).app (op ⦋0⦌) z := fun r => (r.map (f ≫ s)).src_eq
  have hd' : ∀ {z w : B _⦋0⦌} (r : SSet.Edge z w), (g ≫ s).app (op ⦋1⦌) r.edge =
      (g ≫ s).app (op ⦋0⦌) z := fun r => (r.map (g ≫ s)).src_eq
  obtain ⟨r, hr₁, hr₂⟩ := (hel (op ⦋1⦌)).2.2 p.edge q.edge (by
    refine (hd p).trans (Eq.trans ?_ (hd' q).symm)
    exact congrArg (fun t => t.app (op ⦋0⦌) x)
      ((congrArg (· ≫ s) h.w).trans (Category.assoc b g s) |> (Category.assoc a f s).symm.trans))
  refine SSet.π₀.sound (SSet.Edge.mk r ?_ ?_)
  · refine (hel (op ⦋0⦌)).2.1 _ _ ⟨?_, ?_⟩
    · exact ((ConcreteCategory.congr_hom ((Limits.pullback.fst (f ≫ s) (g ≫ s)).naturality
        (SimplexCategory.δ (1 : Fin 2)).op) r).trans ((congrArg (A.δ 1) hr₁).trans p.src_eq)).trans
          (congrArg (fun t => t.app (op ⦋0⦌) x) hfst).symm
    · exact ((ConcreteCategory.congr_hom ((Limits.pullback.snd (f ≫ s) (g ≫ s)).naturality
        (SimplexCategory.δ (1 : Fin 2)).op) r).trans ((congrArg (B.δ 1) hr₂).trans q.src_eq)).trans
          (congrArg (fun t => t.app (op ⦋0⦌) x) hsnd).symm
  · refine (hel (op ⦋0⦌)).2.1 _ _ ⟨?_, ?_⟩
    · exact ((ConcreteCategory.congr_hom ((Limits.pullback.fst (f ≫ s) (g ≫ s)).naturality
        (SimplexCategory.δ (0 : Fin 2)).op) r).trans ((congrArg (A.δ 0) hr₁).trans p.tgt_eq)).trans
          (congrArg (fun t => t.app (op ⦋0⦌) y) hfst).symm
    · exact ((ConcreteCategory.congr_hom ((Limits.pullback.snd (f ≫ s) (g ≫ s)).naturality
        (SimplexCategory.δ (0 : Fin 2)).op) r).trans ((congrArg (B.δ 0) hr₂).trans q.tgt_eq)).trans
          (congrArg (fun t => t.app (op ⦋0⦌) y) hsnd).symm

variable {P X Y Z : SimplicialObject SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {S : Type u} (s : Z ⟶ discreteSpace S)

/-- Over a base equivalent to a discrete space, classes of arrows of a homotopy pullback are the
pairs of classes of arrows of its sides. -/
theorem bijective_mapπ₀_pair (hP : IsSegalSpace P) (hX : IsSegalSpace X) (hY : IsSegalSpace Y)
    (hZ : IsSegalSpace Z) (hs : ∀ n, IsWeakEquivalence (s.app n))
    (h : ∀ n, IsHomotopyPullback (a.app n) (b.app n) (f.app n) (g.app n))
    (x y : (P _⦋0⦌) _⦋0⦌) :
    Function.Bijective fun c => (SSet.mapπ₀ (mapSpace.map a x y) c,
      SSet.mapπ₀ (mapSpace.map b x y) c) := by
  have hw : a ≫ f = b ≫ g := NatTrans.ext (funext fun n => (h n).w)
  have hD : ∀ n, SSet.KanComplex ((discreteSpace S).obj n) := fun _ => discrete_kanComplex S
  let p : X ⊗ Y ⟶ discreteSpace (ULift.{u} Prop) :=
    lift (fst X Y ≫ f ≫ s) (snd X Y ≫ g ≫ s) ≫ discreteEq S
  have hpair : IsFibreOver (lift a b) p truePoint := by
    refine ⟨hP, ?_, isSegalSpace_discreteSpace _, fun n => ?_⟩
    · exact isSegalSpace_tensor hX hY
    · have := hX.kanComplex_obj n
      have := hY.kanComplex_obj n
      have := hZ.kanComplex_obj n
      have := hD n
      have : SSet.KanComplex (terminalSpace.{u}.obj n) := kanComplex_stdSimplex_zero
      have : SSet.KanComplex ((discreteSpace (ULift.{u} Prop)).obj n) := discrete_kanComplex _
      have : SSet.KanComplex ((X ⊗ Y).obj n) := kanComplex_tensor (X.obj n) (Y.obj n)
      have sq := IsPullback.of_hasPullback (f.app n ≫ s.app n) (g.app n ≫ s.app n)
      let m : P.obj n ⟶ Limits.pullback (f.app n ≫ s.app n) (g.app n ≫ s.app n) :=
        Limits.pullback.lift (a.app n) (b.app n) (by rw [reassoc_of% (h n).w])
      have hm : IsWeakEquivalence m := isWeakEquivalence_pullback_lift_of_discrete (hs n) (h n)
      let π := lift (Limits.pullback.fst (f.app n ≫ s.app n) (g.app n ≫ s.app n))
        (Limits.pullback.snd (f.app n ≫ s.app n) (g.app n ≫ s.app n))
      let t := SSet.stdSimplex.isTerminalObj₀.from
        (Limits.pullback (f.app n ≫ s.app n) (g.app n ≫ s.app n))
      have hel := fun i => (Limits.Types.isPullback_iff _ _ _ _).1
        (sq.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj i))
      have sq' : IsPullback π t (p.app n) (truePoint.app n) := by
        refine isPullback_of_forall_app ?_ (fun i z z' h₁ _ => (hel i).2.1 z z'
          ⟨congrArg Prod.fst h₁, congrArg Prod.snd h₁⟩) fun i z o hz => ?_
        · refine NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun z => ?_)
          exact congrArg ULift.up (eq_true (congrArg (fun k => k.app i z) sq.w))
        · obtain ⟨w, hw₁, hw₂⟩ := (hel i).2.2 z.1 z.2
            (of_eq_true (congrArg ULift.down hz))
          exact ⟨w, Prod.ext hw₁ hw₂, point_obj_ext _ _⟩
      have w' : (lift a b).app n ≫ p.app n = (toTerminalSpace P).app n ≫ truePoint.app n := by
        have e : (lift a b).app n = m ≫ π := by
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · rw [Category.assoc, lift_fst, Limits.pullback.lift_fst]; rfl
          · rw [Category.assoc, lift_snd, Limits.pullback.lift_snd]; rfl
        exact (congrArg (· ≫ p.app n) e).trans ((Category.assoc _ _ _).trans
          ((congrArg (m ≫ ·) sq'.w).trans ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ truePoint.app n) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))))
      refine .of_isWeakEquivalence_lift w' ?_
      have e : m ≫ hoPullback.lift sq'.w = hoPullback.lift w' := by
        refine (hoPullback.comp_lift (k := m) sq'.w).trans ?_
        refine hoPullback.lift_congr _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        · rw [Category.assoc, lift_fst, Limits.pullback.lift_fst]; rfl
        · rw [Category.assoc, lift_snd, Limits.pullback.lift_snd]; rfl
      rw [← e]
      exact hm.comp (@isWeakEquivalence_of_isIso _ _ _
        (isIso_hoPullback_lift_of_isPullback (hasConstantPaths_discrete _) sq'))
  constructor
  · intro c c' hc
    have e : (⟨x, y, c⟩ : HoArrow P) = ⟨x, y, c'⟩ := by
      refine hpair.eq_of_map_eq (subsingleton_loops _) rfl rfl
        (HoArrow.eq_of_map_fst_snd rfl rfl ?_ ?_)
      · refine (HoArrow.map_map _ _ _).trans (Eq.trans ?_ (HoArrow.map_map _ _ _).symm)
        rw [lift_fst]
        exact congrArg (fun d => (⟨_, _, d⟩ : HoArrow X)) (congrArg Prod.fst hc)
      · refine (HoArrow.map_map _ _ _).trans (Eq.trans ?_ (HoArrow.map_map _ _ _).symm)
        rw [lift_snd]
        exact congrArg (fun d => (⟨_, _, d⟩ : HoArrow Y)) (congrArg Prod.snd hc)
    exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj e).2)).2
  · rintro ⟨c, d⟩
    let j₀ := ((lift a b).app (op ⦋0⦌)).app (op ⦋0⦌)
    obtain ⟨w, hws, hwt, hw₁, hw₂⟩ := HoArrow.exists_map_fst_snd (⟨_, _, c⟩ : HoArrow X)
      (⟨_, _, d⟩ : HoArrow Y) (x := j₀ x) (y := j₀ y) rfl rfl rfl rfl
    obtain ⟨γ, hγs, hγt, hγ⟩ := hpair.exists_arrow_lift x y w hws hwt
      (discreteSpace_arrow_ext rfl)
    obtain ⟨x', y', e⟩ := γ
    obtain rfl : x' = x := hγs
    obtain rfl : y' = y := hγt
    refine ⟨e, Prod.ext ?_ ?_⟩
    · replace hw₁ := (HoArrow.map_map (lift a b) (fst X Y) ⟨_, _, e⟩).symm.trans
        ((congrArg (HoArrow.map (fst X Y)) hγ).trans hw₁)
      rw [lift_fst] at hw₁
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hw₁).2)).2
    · replace hw₂ := (HoArrow.map_map (lift a b) (snd X Y) ⟨_, _, e⟩).symm.trans
        ((congrArg (HoArrow.map (snd X Y)) hγ).trans hw₂)
      rw [lift_snd] at hw₂
      exact eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hw₂).2)).2

end HigherCat.Bridge
