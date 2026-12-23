import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanComplete
import Canon.HigherCat.LoopGamma
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.ConstantPathsFibre
import Canon.Lemmas.HigherCat.EssentiallyConstantComplete
import Canon.FurtherTheorems.MonoidalTower.Layers.Witnesses.HybridCompletion

/-!
# Loopings of hybrid completions

Looping `k` times commutes with the `k`-hybrid completion, the completion in all directions but the
first `k` (Lemma 2.22 of Calaque and Scheimbauer). A space with a discrete first place has as arrows
between two objects a union of path components of the levels with first index `1`, and a completion
of these levels restricts to unions of path components that correspond to each other.

## Main statements

* `HigherCat.LoopGammaSanity.isDwyerKanEquivalence_hoPullbackFunctor_map`: a Dwyer–Kan equivalence
  over a set induces Dwyer–Kan equivalences of the homotopy fibres.
* `HigherCat.LoopGammaSanity.isCompletion_whiskerLeft_homSpaceMapOfEq`: the arrows between two
  objects of a hybrid completion.
* `HigherCat.LoopGammaSanity.isCompletion_iteratedLoopingMap_of_forall_isCompletion`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat.LoopGammaSanity

open NUpleSimplicialSpace CobordismLow.DualLink FurtherTheorems.MonoidalTower

variable {n : ℕ}

/-! ### Homotopy fibres over a set -/

/-- The homotopy fibre of a map to a set is a union of path components. -/
theorem isComponentInclusion_hoPullback_fst {V : SSet.{u}} {T : Type u} (q : V ⟶ discrete.obj T)
    (t : Δ[0] ⟶ discrete.obj T) : IsComponentInclusion (hoPullback.fst q t) where
  injective l := by
    have : Mono (hoPullback.fst q t) :=
      ⟨fun _ _ h => hoPullback.hom_ext_of_hasConstantPaths (hasConstantPaths_discrete T) h⟩
    exact (mono_iff_injective _).1 inferInstance
  mem_range := by
    rintro m s v ⟨p, hp⟩
    have w : SSet.yonedaEquiv.symm s ≫ q = SSet.stdSimplex.isTerminalObj₀.from _ ≫ t := by
      apply SSet.yonedaEquiv.injective
      have h₁ : q.app _ s = t.app (op ⦋0⦌) ((hoPullback.snd q t).app _ p) :=
        (discrete_app_map q v.op s).symm.trans ((congrArg (q.app (op ⦋0⦌)) hp).symm.trans
          (congrArg (fun φ => φ.app (op ⦋0⦌) p)
            ((hasConstantPaths_discrete T).hoPullback_condition q t)))
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      refine h₁.trans (Eq.trans ?_ (discrete_app_map t v.op _))
      exact congrArg (t.app (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.injective
        (Subsingleton.elim (α := Fin 1) _ _))
    refine ⟨SSet.yonedaEquiv (hoPullback.lift w), ?_⟩
    rw [← SSet.yonedaEquiv_comp, hoPullback.lift_fst, Equiv.apply_symm_apply]

/-- A vertex lies in the image of a homotopy fibre over an element of a set exactly when it lies
over this element. -/
theorem mem_range_hoPullback_fst_iff {V : SSet.{u}} {T : Type u} (q : V ⟶ discrete.obj T)
    (t : Δ[0] ⟶ discrete.obj T) (z : V _⦋0⦌) :
    z ∈ Set.range ((hoPullback.fst q t).app (op ⦋0⦌)) ↔
      q.app (op ⦋0⦌) z = t.app (op ⦋0⦌) pointVertex := by
  refine ⟨?_, fun h => hoPullback.exists_fst_app_eq q t z h⟩
  rintro ⟨p, rfl⟩
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) p)
    ((hasConstantPaths_discrete T).hoPullback_condition q t)).trans ?_
  exact congrArg (t.app (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.injective
    (Subsingleton.elim (α := Fin 1) _ _))

/-- The homotopy fibre of a map to a set has the same arrows. -/
theorem isWeakEquivalence_homSpaceMapOfEq_hoPullbackFunctor_fst
    {V : NUpleSimplicialSpace.{u} (n + 1)} {T : Type u} (q : V ⟶ const (n + 1) (discrete.obj T))
    (t : const (n + 1) Δ[0] ⟶ const (n + 1) (discrete.obj T)) {x x' : Obj (hoPullbackFunctor q t)}
    {y y' : V.Obj} (hx : objMap (hoPullbackFunctor.fst q t) x = y)
    (hx' : objMap (hoPullbackFunctor.fst q t) x' = y') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMapOfEq (hoPullbackFunctor.fst q t) hx hx').app K) := by
  have hf : ∀ M, IsComponentInclusion ((hoPullbackFunctor.fst q t).app M) :=
    fun M => isComponentInclusion_hoPullback_fst (q.app M) (t.app M)
  dsimp only [homSpaceMapOfEq, hoPullbackFunctor.map]
  generalize_proofs h₁ h₂
  refine @isWeakEquivalence_of_isIso _ _ _ ((hf _).isIso_hoPullback_map (.of_isIso (𝟙 _))
    ((hf _).tensorHom (hf _)) h₁ h₂ (fun p => ⟨p, rfl⟩) ?_)
  rintro z ⟨⟨a, b⟩, h⟩
  refine (mem_range_hoPullback_fst_iff _ _ z).2 ?_
  have e := q.naturality ((consFunctor n).map
    (Prod.mkHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 K.unop))).op
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) z) e).symm.trans
    ((congrArg ((q.app _).app (op ⦋0⦌)) (congrArg Prod.fst h).symm).trans
      (((mem_range_hoPullback_fst_iff (q.app _) (t.app _) _).1 ⟨a, rfl⟩).trans ?_))
  exact congrArg (fun φ => φ.app (op ⦋0⦌) pointVertex)
    ((const_natTrans_app_eq t (op ((consFunctor n).obj (⦋0⦌, K.unop)))).trans
      (const_natTrans_app_eq t (op ((consFunctor n).obj (⦋1⦌, K.unop)))).symm)

/-- Vertices of a union of path components of a Kan complex that are joined by an edge in it are
joined by an edge in the union. -/
theorem nonempty_edge_of_isComponentInclusion {A X : SSet.{u}} {i : A ⟶ X}
    (hi : IsComponentInclusion i) [SSet.KanComplex X] {a b : A _⦋0⦌}
    (h : SSet.π₀.mk (i.app _ a) = SSet.π₀.mk (i.app _ b)) : Nonempty (SSet.Edge a b) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ h
  obtain ⟨e', he⟩ := hi.mem_range e.edge (SimplexCategory.δ 1) ⟨a, e.src_eq.symm⟩
  have key (j : Fin 2) : i.app _ (A.δ j e') = X.δ j e.edge :=
    (NatTrans.naturality_apply i _ _).trans (congrArg (X.δ j) he)
  exact ⟨SSet.Edge.mk e' (hi.injective _ ((key 1).trans e.src_eq))
    (hi.injective _ ((key 0).trans e.tgt_eq))⟩

/-- A Dwyer–Kan equivalence to a complete n-fold Segal space over a set induces Dwyer–Kan
equivalences of the homotopy fibres. -/
theorem isDwyerKanEquivalence_hoPullbackFunctor_map : ∀ {n : ℕ} {U V : NUpleSimplicialSpace.{u} n}
    {f : U ⟶ V}, IsDwyerKanEquivalence f → IsNFoldSegal U → (∀ K, SSet.KanComplex (U.obj K)) →
      IsCompleteNFoldSegal V → ∀ {T : Type u} (q : V ⟶ const n (discrete.obj T))
        (t : const n Δ[0] ⟶ const n (discrete.obj T)),
        IsDwyerKanEquivalence (hoPullbackFunctor.map (f := f ≫ q) (g := t) (f' := q) (g' := t)
          f (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm))
  | 0, U, V, f, hf, hU, kU, hV, T, q, t => by
    have := kU (op (zeroIndex 0))
    have := hV.2.1 (zeroIndex 0)
    have := discrete_kanComplex T
    have := kanComplex_stdSimplex_zero.{u}
    exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence hf (isWeakEquivalence_id Δ[0])
      (isWeakEquivalence_id (discrete.obj T)) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  | n + 1, U, V, f, hf, hU, kU, hV, T, q, t => by
    let F : hoPullbackFunctor (f ≫ q) t ⟶ hoPullbackFunctor q t := hoPullbackFunctor.map
      f (𝟙 _) (𝟙 _) (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm)
    have w : F ≫ hoPullbackFunctor.fst q t = hoPullbackFunctor.fst (f ≫ q) t ≫ f := by
      ext K : 2
      exact hoPullback.map_fst _ _ _ (Category.comp_id _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    refine ⟨fun y => ?_, fun x x' => ?_⟩
    · have := hV.2.1 (zeroIndex (n + 1))
      have hp := isComponentInclusion_hoPullback_fst (q.app (op (zeroIndex (n + 1))))
        (t.app (op (zeroIndex (n + 1))))
      obtain ⟨u, hu⟩ := hf.1 (objMap (hoPullbackFunctor.fst q t) y)
      have h := (isEquivalentObj_iff_of_isCompleteNFoldSegal hV _ _).1 hu
      obtain ⟨x, rfl⟩ := (mem_range_hoPullback_fst_iff ((f ≫ q).app _) (t.app _) u).2
        ((mem_range_hoPullback_fst_iff (q.app _) (t.app _) _).1
          ((hp.mem_range_of_π₀_eq h).2 ⟨y, rfl⟩))
      obtain ⟨e⟩ := nonempty_edge_of_isComponentInclusion hp (a := objMap F x) (b := y)
        ((congrArg (fun φ => SSet.π₀.mk (objMap φ x)) w).trans h)
      exact ⟨x, isEquivalentObj_of_edge _ e⟩
    · have hS : ∀ {W : NUpleSimplicialSpace.{u} (n + 1)} (r : W ⟶ const (n + 1) (discrete.obj T)),
          IsNFoldSegal W → IsNFoldSegal (hoPullbackFunctor r t) := fun r hW =>
        have := discrete_kanComplex T
        have := kanComplex_stdSimplex_zero.{u}
        isNFoldSegal_hoPullbackFunctor r t hW (isNFoldSegal_const _ _) (isNFoldSegal_const _ _)
      have hx (z) : objMap (hoPullbackFunctor.fst q t) (objMap F z) =
          objMap f (objMap (hoPullbackFunctor.fst (f ≫ q) t) z) := congrArg (objMap · z) w
      refine (isDwyerKanEquivalence_iff_of_levelwise (f' := homSpaceMap f _ _)
        (a := homSpaceMapOfEq (hoPullbackFunctor.fst (f ≫ q) t) rfl rfl)
        (b := homSpaceMapOfEq (hoPullbackFunctor.fst q t) (hx x) (hx x')) ?_
        ((hS _ hU).homSpace x x') ((hS _ hV.1).homSpace _ _) (hU.homSpace _ _) (hV.1.homSpace _ _)
        (isWeakEquivalence_homSpaceMapOfEq_hoPullbackFunctor_fst _ _ _ _)
        (isWeakEquivalence_homSpaceMapOfEq_hoPullbackFunctor_fst _ _ _ _)
        (kanComplex_homSpace_obj (hS _ hU).kanComplex_level _ _)
        (kanComplex_homSpace_obj (hS _ hV.1).kanComplex_level _ _)
        (kanComplex_homSpace_obj kU _ _) (kanComplex_homSpace_obj hV.1.kanComplex_level _ _)).2
          (hf.2 _ _)
      have h (z) : objMap (F ≫ hoPullbackFunctor.fst q t) z =
        objMap f (objMap (hoPullbackFunctor.fst (f ≫ q) t) z) := hx z
      exact (homSpaceMapOfEq_comp F _ rfl rfl (hx x) (hx x') (h x) (h x')).symm.trans
        ((homSpaceMapOfEq_congr w _ _ rfl rfl).trans (homSpaceMapOfEq_comp _ f rfl rfl rfl rfl _ _))

/-- Dwyer–Kan equivalences restrict to homotopy fibres over homotopically discrete constant
diagrams. -/
theorem isDwyerKanEquivalence_hoPullbackFunctor_map_of_discrete
    {U V B C : NUpleSimplicialSpace.{u} n} {f : U ⟶ V} {g : B ⟶ C} {r : U ⟶ B} {s : V ⟶ C}
    {b : const n Δ[0] ⟶ B} {c : const n Δ[0] ⟶ C}
    (hf : IsDwyerKanEquivalence f) (hg : ∀ K, IsWeakEquivalence (g.app K)) {T : Type u}
    {β : C ⟶ const n (discrete.obj T)} (hβ : ∀ K, IsWeakEquivalence (β.app K))
    (hU : IsNFoldSegal U) (hV : IsCompleteNFoldSegal V) (hB : IsNFoldSegal B) (hC : IsNFoldSegal C)
    (kU : ∀ K, SSet.KanComplex (U.obj K)) (kB : ∀ K, SSet.KanComplex (B.obj K))
    (kC : ∀ K, SSet.KanComplex (C.obj K)) (h₁ : r ≫ g = f ≫ s) (h₂ : b ≫ g = 𝟙 _ ≫ c) :
    IsDwyerKanEquivalence (hoPullbackFunctor.map f (𝟙 _) g h₁ h₂) := by
  have := discrete_kanComplex T
  have := kanComplex_stdSimplex_zero.{u}
  have kV (K) : SSet.KanComplex (V.obj K) := hV.2.1 K.unop
  have k₀ (K) : SSet.KanComplex ((const n (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  have kT (K) : SSet.KanComplex ((const n (discrete.obj T)).obj K) := discrete_kanComplex T
  have e₁ : r ≫ g ≫ β = 𝟙 U ≫ f ≫ s ≫ β := by
    rw [← Category.assoc, h₁, Category.assoc, Category.id_comp]
  have e₂ : b ≫ g ≫ β = 𝟙 _ ≫ c ≫ β := by rw [← Category.assoc, h₂, Category.assoc]
  refine (isDwyerKanEquivalence_iff_of_levelwise
    (a := hoPullbackFunctor.map (f' := f ≫ s ≫ β) (g' := c ≫ β) (𝟙 U) (𝟙 _) (g ≫ β) e₁ e₂)
    (b := hoPullbackFunctor.map (f' := s ≫ β) (g' := c ≫ β) (𝟙 V) (𝟙 _) β
      (Category.id_comp _).symm (Category.id_comp _).symm)
    (hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ((Category.comp_id _).trans
      (Category.id_comp _).symm) rfl (Category.comp_id _).symm)
    (isNFoldSegal_hoPullbackFunctor _ _ hU hB (isNFoldSegal_const _ _))
    (isNFoldSegal_hoPullbackFunctor _ _ hV.1 hC (isNFoldSegal_const _ _))
    (isNFoldSegal_hoPullbackFunctor _ _ hU (isNFoldSegal_const _ _) (isNFoldSegal_const _ _))
    (isNFoldSegal_hoPullbackFunctor _ _ hV.1 (isNFoldSegal_const _ _) (isNFoldSegal_const _ _))
    (fun K => isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) ((hg K).comp (hβ K)) (NatTrans.congr_app e₁ K)
      (NatTrans.congr_app e₂ K))
    (fun K => isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) (hβ K) (Category.id_comp _).symm (Category.id_comp _).symm)
    (fun K => kanComplex_hoPullback (r.app K) (b.app K))
    (fun K => kanComplex_hoPullback (s.app K) (c.app K))
    (fun K => kanComplex_hoPullback ((f ≫ s ≫ β).app K) ((c ≫ β).app K))
    (fun K => kanComplex_hoPullback ((s ≫ β).app K) ((c ≫ β).app K))).2
    (isDwyerKanEquivalence_hoPullbackFunctor_map hf hU kU hV (s ≫ β) (c ≫ β))

/-! ### Arrows and loopings of hybrid completions -/

/-- If the first place is discrete, the levels with first index `0` are those of a set. -/
theorem exists_curry_zero_of_satisfiesSC {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : SatisfiesSC X 0) : ∃ (S : Type u) (α : X.curry _⦋0⦌ ⟶ const n (discrete.obj S)),
      ∀ K, IsWeakEquivalence (α.app K) := by
  have h' := h (zeroIndex _)
  rw [freezeFunctor_zero_eq] at h'
  obtain ⟨S, α, hα⟩ := h'
  exact ⟨S, Functor.whiskerLeft (consAt n ⦋0⦌).op α, fun K => hα _⟩

/-- Putting `k + 1` entries in front is putting the last `k` of them in front and then the first. -/
theorem prependFunctor_cons {d k : ℕ} (a : SimplexCategory) (l : Fin k → SimplexCategory) :
    prependFunctor (d := d) (Fin.cons a l) = prependFunctor l ⋙ consAt (d + k) a := by
  refine Functor.pi_ext _ _ fun j => ?_
  induction j using Fin.cases with
  | zero =>
    exact prependFunctor_eval_of_lt (d := d) (k := k + 1) _ (i := (0 : Fin (d + k + 1))) k.succ_pos
  | succ j =>
    obtain h | ⟨i, rfl⟩ := lt_or_exists_addNat j
    · exact (prependFunctor_eval_of_lt (d := d) (k := k + 1) _ (i := j.succ)
        (Nat.succ_lt_succ h)).trans (prependFunctor_eval_of_lt l h).symm
    · exact (prependFunctor_eval_addNat (Fin.cons a l : Fin (k + 1) → SimplexCategory) i).trans
        (prependFunctor_eval_addNat l i).symm

/-- The arrows between two objects of a hybrid completion: at all values of the first `k` of the
remaining indices the induced map is a completion. -/
theorem isCompletion_whiskerLeft_homSpaceMapOfEq {d k : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (d + k + 1)} {c : X ⟶ Y} (hX : IsNFoldSegal X)
    (hY : IsHybrid (k + 1) Y)
    (hc : ∀ l : Fin (k + 1) → SimplexCategory,
      IsCompletion (Functor.whiskerLeft (prependFunctor (d := d) l).op c)) {x x' : X.Obj}
    {y y' : Y.Obj} (hx : objMap c x = y) (hx' : objMap c x' = y') (l : Fin k → SimplexCategory) :
    IsCompletion
      (Functor.whiskerLeft (prependFunctor (d := d) l).op (homSpaceMapOfEq c hx hx')) := by
  have key (a : SimplexCategory) : IsCompletion
      (Functor.whiskerLeft (prependFunctor (d := d) l).op ((curryMap c).app (op a))) := by
    have h := hc (Fin.cons a l)
    rw [prependFunctor_cons] at h
    exact h
  have h₀ := key ⦋0⦌
  have h₁ := key ⦋1⦌
  have kX (K) : SSet.KanComplex (X.obj K) := hX.kanComplex_level K
  have kY (K) : SSet.KanComplex (Y.obj K) := hY.2.1 K.unop
  have kX₀ (K) : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have kY₀ (K) : SSet.KanComplex ((Y.curry _⦋0⦌).obj K) := kY _
  have := kanComplex_stdSimplex_zero.{u}
  obtain ⟨T, β, hβ⟩ := exists_curry_zero_of_satisfiesSC
    (SatisfiesSC.tensor kY kY (hY.2.2.2 0 k.succ_pos) (hY.2.2.2 0 k.succ_pos))
  have cX : IsCompleteNFoldSegal ((prependFunctor (d := d) l).op ⋙ X.curry _⦋0⦌) :=
    (hX.isEssentiallyConstant_curry_zero.comp _).isCompleteNFoldSegal fun _ => kX _
  have hg := h₀.2.2.isWeakEquivalence_app_of_isCompleteNFoldSegal cX h₀.2.1
  let F := (prependFunctor (d := d) l).op
  have sX : IsNFoldSegal (F ⋙ X.homSpace x x') := isNFoldSegal_hoPullbackFunctor
    (Functor.whiskerLeft F (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))
    (Functor.whiskerLeft F (lift (X.objPoint x) (X.objPoint x'))) h₁.1
      (isNFoldSegal_tensor h₀.1 h₀.1) (isNFoldSegal_const d Δ[0])
  refine ⟨sX, isCompleteNFoldSegal_prependFunctor (hY.homSpace _ _) l, ?_⟩
  have e₁ : lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((curryMap c).app (op ⦋0⦌) ⊗ₘ (curryMap c).app (op ⦋0⦌)) =
      (curryMap c).app (op ⦋1⦌) ≫ lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by ext : 1 <;> simp
  have e₂ : lift (X.objPoint x) (X.objPoint x') ≫
        ((curryMap c).app (op ⦋0⦌) ⊗ₘ (curryMap c).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift (Y.objPoint y) (Y.objPoint y') := by
    subst hx hx'
    ext : 1 <;> simp [objPoint_comp_curryMap]
  exact isDwyerKanEquivalence_hoPullbackFunctor_map_of_discrete
    (f := Functor.whiskerLeft F ((curryMap c).app (op ⦋1⦌)))
    (g := Functor.whiskerLeft F ((curryMap c).app (op ⦋0⦌) ⊗ₘ (curryMap c).app (op ⦋0⦌)))
    (r := Functor.whiskerLeft F (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))
    (s := Functor.whiskerLeft F (lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)))
    (b := Functor.whiskerLeft F (lift (X.objPoint x) (X.objPoint x')))
    (c := Functor.whiskerLeft F (lift (Y.objPoint y) (Y.objPoint y')))
    (β := Functor.whiskerLeft F β) h₁.2.2
    (fun K => isWeakEquivalence_tensorHom_of_kanComplex (hg K) (hg K)) (fun K => hβ _) h₁.1 h₁.2.1
    (isNFoldSegal_tensor h₀.1 h₀.1) (isNFoldSegal_tensor h₀.2.1.1 h₀.2.1.1) (fun _ => kX _)
    (fun K => kanComplex_tensor ((X.curry _⦋0⦌).obj (F.obj K)) ((X.curry _⦋0⦌).obj (F.obj K)))
    (fun K => kanComplex_tensor ((Y.curry _⦋0⦌).obj (F.obj K)) ((Y.curry _⦋0⦌).obj (F.obj K)))
    (congrArg (Functor.whiskerLeft F) e₁) (congrArg (Functor.whiskerLeft F) e₂)

/-- Lemma 2.22 of Calaque and Scheimbauer: looping `k` times commutes with the `k`-hybrid
completion. If a map `c` from an (n+k)-fold Segal space to a `k`-hybrid one is a completion in the
last directions at all values of the first `k` indices, then it induces a completion of the `k`-fold
loopings. -/
theorem isCompletion_iteratedLoopingMap_of_forall_isCompletion : ∀ (k : ℕ) {d : ℕ}
    {X Y : NUpleSimplicialSpace.{u} (d + k)} {c : X ⟶ Y}, IsNFoldSegal X → IsHybrid k Y →
      (∀ l : Fin k → SimplexCategory,
        IsCompletion (Functor.whiskerLeft (prependFunctor (d := d) l).op c)) →
      ∀ {x : X.Obj} {y : Y.Obj} (h : objMap c x = y), IsCompletion (iteratedLoopingMap k c h)
  | 0, d, X, Y, c, _, _, hc, _, _, _ => by
    have e : prependFunctor (fun i : Fin 0 => i.elim0) = 𝟭 (Fin d → SimplexCategory) :=
      Functor.pi_ext _ _ fun j => prependFunctor_eval_addNat _ j
    have h := hc fun i => i.elim0
    rw [e] at h
    exact h
  | k + 1, d, X, Y, c, hX, hY, hc, x, y, h =>
    isCompletion_iteratedLoopingMap_of_forall_isCompletion k (d := d) (hX.homSpace (n := d + k) x x)
      (hY.homSpace (n := d + k) y y)
      (isCompletion_whiskerLeft_homSpaceMapOfEq (d := d) (k := k) hX hY hc h h)
      (objMap_homSpaceMapOfEq_idHom (n := d + k) c h)

end HigherCat.LoopGammaSanity
