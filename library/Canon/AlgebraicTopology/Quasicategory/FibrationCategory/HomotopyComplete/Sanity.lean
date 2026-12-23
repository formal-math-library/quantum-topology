import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.HomotopyComplete
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic
import Mathlib.Data.Countable.Small

noncomputable section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed
open HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic.ThinTools
open HT.Witnesses.AlgebraicTopology.Quasicategory.FibrationCategory.Basic.Model

namespace SSet.HomotopyCompleteSanity

universe w u

/-- The vertex `a` of `N(C)`. -/
abbrev vert {C : Type u} [Category.{u} C] (a : C) : (nerve C) _⦋0⦌ := nerveEquiv.symm a

/-- The vertex `i` of `N(Discrete I)`. -/
abbrev dvert {I : Type u} (i : I) : (nerve (Discrete I)) _⦋0⦌ := nerveEquiv.symm ⟨i⟩

/-- The edge `a ⟶ b` of a thin simplicial set over `R a b`. -/
def thinEdge {Q : SSet.{u}} (T : Thin Q) {a b : Q _⦋0⦌} (h : T.R a b) : Edge a b :=
  Edge.mk (yonedaEquiv (edgeMap T h))
    ((δ_one_eq_vtx _).trans (by rw [vtx_yonedaEquiv, edgeMap_zero]))
    ((δ_zero_eq_vtx _).trans (by rw [vtx_yonedaEquiv, edgeMap_one]))

/-- A family of vertices indexed by `I`, as a diagram `N(Discrete I) ⟶ Q`. -/
def family {Q : SSet.{u}} (T : Thin Q) {I : Type u} (φ : I → Q _⦋0⦌) :
    nerve (Discrete I) ⟶ Q :=
  T.lift (fun k => φ (nerveEquiv k).as) fun e => by
    have h : (e.obj 0).as = (e.obj 1).as := Discrete.eq_of_hom (e.map (homOfLE (Fin.zero_le 1)))
    change T.R (φ (e.obj 0).as) (φ (e.obj 1).as)
    rw [h]
    exact T.refl _

theorem family_app {Q : SSet.{u}} (T : Thin Q) {I : Type u} (φ : I → Q _⦋0⦌)
    (k : (nerve (Discrete I)) _⦋0⦌) : (family T φ).app _ k = φ (nerveEquiv k).as :=
  T.lift_app _ _ k

/-- Example 7.5.9 on a thin `Q` with final vertex `e`: weak equivalences the edges with equal
endpoints, all edges fibrations. -/
def thinData {Q : SSet.{u}} (e : Q _⦋0⦌) : FibrationData Q :=
  FibrationData.mk e {s | vtx s 0 = vtx s 1} Set.univ

theorem isFibrant_thinData {Q : SSet.{u}} (T : Thin Q) {e : Q _⦋0⦌} (he : ∀ x, T.R x e)
    (x : Q _⦋0⦌) : (thinData e).IsFibrant x :=
  ⟨thinEdge T (he x), Set.mem_univ _⟩

theorem rel_top {P : Type u} [Preorder P] [OrderTop P] (x : (nerve P) _⦋0⦌) :
    (thinNerve P).R x (nerveEquiv.symm ⊤) := by
  change nerveEquiv x ≤ nerveEquiv (nerveEquiv.symm ⊤)
  rw [Equiv.apply_symm_apply]
  exact le_top

theorem vtx_op {X : SSet.{u}} {n : ℕ} (x : X.op _⦋n⦌) (i : Fin (n + 1)) :
    vtx x i = opObjEquiv.symm (vtx (opObjEquiv x) i.rev) := by
  rw [vtx, op_map]
  congr 2

instance : (opFunctor.{u}).Faithful := opEquivalence.faithful_functor

/-- The opposite of a thin simplicial set is thin, over the reversed relation. -/
def thinOp {X : SSet.{u}} (T : Thin X) : Thin X.op where
  R a b := T.R (opObjEquiv b) (opObjEquiv a)
  sep A f g h := by
    apply opFunctor.map_injective
    apply (cancel_mono (opFunctorCompOpFunctorIso.hom.app X)).1
    exact T.sep _ _ fun a => h a
  rel e := by
    rw [vtx_op, vtx_op]
    exact T.rel (opObjEquiv e)
  trans h₁ h₂ := T.trans h₂ h₁
  lift {A} φ hφ := opFunctorCompOpFunctorIso.inv.app A ≫ opFunctor.map
    (T.lift (fun a => opObjEquiv (φ (opObjEquiv a))) fun e => by
      rw [vtx_op, vtx_op]
      exact hφ (opObjEquiv e))
  lift_app φ hφ a := by exact T.lift_app (fun a => opObjEquiv (φ (opObjEquiv a))) _ a

theorem mem_fullSubcomplex_zero {X : SSet.{u}} {Q : X _⦋0⦌ → Prop} {x : X _⦋0⦌} :
    x ∈ (fullSubcomplex X Q).obj (op ⦋0⦌) ↔ Q x := by
  have h : ∀ f : ⦋0⦌ ⟶ ⦋0⦌, X.map f.op x = x := fun f => by
    rw [SimplexCategory.isTerminalZero.hom_ext f (𝟙 _)]
    simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply]
  constructor
  · intro hx
    have := (show ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Q (X.map f.op x) from hx) (𝟙 _)
    rwa [h] at this
  · intro hx
    show ∀ f : ⦋0⦌ ⟶ ⦋0⦌, Q (X.map f.op x)
    intro f
    rwa [h]

/-- A diagram is determined by its vertex of `Fun(K, X)`. -/
theorem diagramVertex_injective {K X : SSet.{u}} {G G' : K ⟶ X}
    (h : diagramVertex G = diagramVertex G') : G = G' := by
  have h1 : curry (fst K Δ[0] ≫ G) = curry (fst K Δ[0] ≫ G') := yonedaEquiv.injective h
  have h2 : fst K Δ[0] ≫ G = fst K Δ[0] ≫ G' := by
    rw [← uncurry_curry (fst K Δ[0] ≫ G), h1, uncurry_curry]
  have h3 := lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫= h2
  simpa only [lift_fst_assoc, Category.id_comp] using h3

/-- In a thin `Q` with a final vertex and infima of all families, Example 7.5.9's data is
homotopy complete. -/
theorem isHomotopyComplete_thinData {Q : SSet.{u}} (T : Thin Q) (e : Q _⦋0⦌)
    (he : ∀ x, T.R x e) (hanti : ∀ a b, T.R a b → T.R b a → a = b)
    (hinf : ∀ (I : Type u) (p : nerve (Discrete I) ⟶ Q), ∃ m, (∀ k, T.R m (p.app _ k)) ∧
      ∀ a, (∀ k, T.R a (p.app _ k)) → T.R a m) :
    FibrationData.IsHomotopyComplete.{w} (thinData e) where
  exists_isLimitCone := by
    intro I _ p _
    obtain ⟨m, hm, hmax⟩ := hinf I p
    refine ⟨mkCone p T m hm, isLimitCone_of_thin p T _ fun c => ?_, isFibrant_thinData T he _⟩
    rw [coneApex_mkCone]
    exact hmax _ (rel_coneApex T c)
  mem_fibrations := by
    intros
    exact Set.mem_univ _
  mem_weakEquivalences := by
    intro I _ p q f c d g _ _ _ hw hc hd _
    have hpq (k : (nerve (Discrete I)) _⦋0⦌) : p.app _ k = q.app _ k := by
      have h : vtx (f k).edge 0 = vtx (f k).edge 1 := hw k
      rwa [(vtx_edge (f k)).1, (vtx_edge (f k)).2] at h
    have h₁ : T.R (coneApex c) (coneApex d) := by
      have := rel_apex_of_isLimitCone T hd (mkCone q T (coneApex c) fun k => by
        rw [← hpq k]; exact rel_coneApex T c k)
      rwa [coneApex_mkCone] at this
    have h₂ : T.R (coneApex d) (coneApex c) := by
      have := rel_apex_of_isLimitCone T hc (mkCone p T (coneApex d) fun k => by
        rw [hpq k]; exact rel_coneApex T d k)
      rwa [coneApex_mkCone] at this
    show vtx g.edge 0 = vtx g.edge 1
    rw [(vtx_edge g).1, (vtx_edge g).2]
    exact hanti _ _ h₁ h₂

/-- Example 7.7.3: the nerve of a complete lattice, with the invertible maps as weak
equivalences and `⊤` as final object, is homotopy `w`-complete. -/
theorem isHomotopyComplete_completeLattice (P : Type u) [CompleteLattice P] :
    FibrationData.IsHomotopyComplete.{w} (thinData (vert (⊤ : P))) :=
  isHomotopyComplete_thinData (thinNerve P) _ rel_top
    (fun _ _ h₁ h₂ => nerveEquiv.injective (le_antisymm h₁ h₂)) fun I p =>
      ⟨vert (⨅ k : (nerve (Discrete I)) _⦋0⦌, nerveEquiv (p.app _ k)), fun k => by
        change nerveEquiv (nerveEquiv.symm _) ≤ _
        rw [Equiv.apply_symm_apply]
        exact iInf_le _ k, fun a ha => by
        change nerveEquiv a ≤ nerveEquiv (nerveEquiv.symm _)
        rw [Equiv.apply_symm_apply]
        exact le_iInf ha⟩

/-- Cisinski, Example 7.7.3 and Definition 7.7.2: `N(ℕ∞)`, with final object `∞` and the
identities as weak equivalences, is homotopy `w`-complete: every family has a product, its
infimum. -/
theorem isHomotopyComplete_enat :
    FibrationData.IsHomotopyComplete.{w} (thinData (vert (⊤ : ℕ∞))) :=
  isHomotopyComplete_completeLattice ℕ∞

/-- Converse example: `N(ℕᵒᵈ)` has finite limits but no product of `n ↦ n`, so it is not
homotopy complete. -/
theorem not_isHomotopyComplete_natDual :
    ¬ FibrationData.IsHomotopyComplete.{w} (thinData (vert (⊤ : ℕᵒᵈ))) := by
  intro h
  obtain ⟨c, -, -⟩ := h.exists_isLimitCone ℕ
    (family (thinNerve ℕᵒᵈ) fun n : ℕ => vert (OrderDual.toDual n))
    fun _ => isFibrant_thinData (thinNerve ℕᵒᵈ) rel_top _
  have h₂ : nerveEquiv (coneApex c) ≤ nerveEquiv ((family (thinNerve ℕᵒᵈ)
      fun n : ℕ => vert (OrderDual.toDual n)).app _
        (dvert (OrderDual.ofDual (nerveEquiv (coneApex c)) + 1))) :=
    rel_coneApex (thinNerve ℕᵒᵈ) c _
  rw [family_app] at h₂
  simp only [vert, dvert, Equiv.apply_symm_apply] at h₂
  exact absurd (OrderDual.le_toDual.1 h₂) (by omega)

/-- Degenerate: with no weak equivalences, `N(Fin 2)` is not homotopy complete: the empty
product of trivial fibrations is `1 ⟶ 1`, which is not a weak equivalence. -/
theorem not_isHomotopyComplete_empty :
    ¬ FibrationData.IsHomotopyComplete.{w}
      (FibrationData.mk (vert (⊤ : Fin 2)) ∅ Set.univ) := by
  intro h
  have hk : (nerve (Discrete PEmpty.{1})) _⦋0⦌ → False := fun k => (nerveEquiv k).as.elim
  let p : nerve (Discrete PEmpty.{1}) ⟶ nerve (Fin 2) := family (thinNerve (Fin 2)) PEmpty.elim
  have hc0 := coneApex_mkCone p (thinNerve (Fin 2)) (nerveEquiv.symm ⊤) fun k => (hk k).elim
  generalize mkCone p (thinNerve (Fin 2)) (nerveEquiv.symm ⊤) (fun k => (hk k).elim) = c at hc0
  have hc : IsLimitCone c := isLimitCone_of_thin p (thinNerve (Fin 2)) c fun w => by
    rw [hc0]; exact rel_top _
  have := h.mem_weakEquivalences PEmpty p p (fun k => (hk k).elim) c c (Edge.id _)
    (fun k => (hk k).elim) (fun k => (hk k).elim) (fun k => (hk k).elim) (fun k => (hk k).elim)
    hc hc fun k => (hk k).elim
  exact Set.notMem_empty _ this

theorem rel_bot_op {P : Type u} [Preorder P] [OrderBot P] (x : (nerve P).op _⦋0⦌) :
    (thinOp (thinNerve P)).R x (opObjEquiv.symm (vert ⊥)) := by
  change nerveEquiv (nerveEquiv.symm (⊥ : P)) ≤ nerveEquiv (opObjEquiv x)
  rw [Equiv.apply_symm_apply]
  exact bot_le

/-- Test (dual of Example 7.7.3): the nerve of a complete lattice, with the invertible maps as
weak equivalences and all maps as cofibrations, is homotopy cocomplete. -/
theorem isHomotopyCocomplete_completeLattice (P : Type u) [CompleteLattice P] :
    FibrationData.IsHomotopyCocomplete.{w} (X := nerve P)
      (thinData (opObjEquiv.symm (vert (⊥ : P)))) :=
  isHomotopyComplete_thinData (thinOp (thinNerve P)) _ rel_bot_op
    (fun _ _ h₁ h₂ => opObjEquiv.injective (nerveEquiv.injective (le_antisymm h₂ h₁)))
    fun I p => ⟨opObjEquiv.symm (vert (⨆ k : (nerve (Discrete I)) _⦋0⦌,
      nerveEquiv (opObjEquiv (p.app _ k)))),
      fun k => by
        change _ ≤ nerveEquiv (nerveEquiv.symm _)
        rw [Equiv.apply_symm_apply]
        exact le_iSup (fun k : (nerve (Discrete I)) _⦋0⦌ =>
          nerveEquiv (opObjEquiv (p.app _ k))) k, fun a ha => by
        change nerveEquiv (nerveEquiv.symm _) ≤ _
        rw [Equiv.apply_symm_apply]
        exact iSup_le ha⟩

/-- Non-instance: `N(ℕ)` with the dual data is not homotopy cocomplete: `n ↦ n` has no
coproduct. A definition taking products in `N(ℕ)` itself would accept it. -/
theorem not_isHomotopyCocomplete_nat :
    ¬ FibrationData.IsHomotopyCocomplete.{w} (X := nerve ℕ)
      (thinData (opObjEquiv.symm (vert (0 : ℕ)))) := by
  intro h
  obtain ⟨c, -, -⟩ := h.exists_isLimitCone ℕ
    (family (thinOp (thinNerve ℕ)) fun n : ℕ => opObjEquiv.symm (vert n))
    fun _ => isFibrant_thinData (thinOp (thinNerve ℕ)) rel_bot_op _
  have h₂ : nerveEquiv (opObjEquiv ((family (thinOp (thinNerve ℕ))
      fun n : ℕ => opObjEquiv.symm (vert n)).app _
        (dvert (nerveEquiv (opObjEquiv (coneApex c)) + 1)))) ≤
      nerveEquiv (opObjEquiv (coneApex c)) :=
    rel_coneApex (thinOp (thinNerve ℕ)) c _
  have h₃ : nerveEquiv (opObjEquiv ((family (thinOp (thinNerve ℕ))
      fun n : ℕ => opObjEquiv.symm (vert n)).app _
        (dvert (nerveEquiv (opObjEquiv (coneApex c)) + 1)))) =
      nerveEquiv (opObjEquiv (coneApex c)) + 1 := by
    rw [family_app]
    show nerveEquiv (vert ((nerveEquiv (dvert _)).as)) = _
    simp only [vert, dvert, Equiv.apply_symm_apply]
  rw [h₃] at h₂
  omega

/-- The identity is homotopy continuous as soon as it is left exact. -/
theorem isHomotopyContinuous_id {X : SSet.{u}} (S : FibrationData X)
    (h : S.IsLeftExact S (𝟙 X)) : FibrationData.IsHomotopyContinuous.{w} S S (𝟙 X) := by
  refine ⟨h, ?_⟩
  intro I _ p c _ hc
  rw [Category.comp_id]
  refine ⟨c, rfl, ?_, hc⟩
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- A monotone map of linear orders preserving `⊤` is left exact for Example 7.5.9's data. -/
theorem isLeftExact_monotone {P R : Type u} [LinearOrder P] [OrderTop P] [LinearOrder R]
    [OrderTop R] (φ : P → R) (hφ : Monotone φ) (htop : φ ⊤ = ⊤) :
    (thinData (vert (⊤ : P))).IsLeftExact (thinData (vert (⊤ : R)))
      (nerveMap hφ.functor) where
  isHomTerminal_map := isHomTerminal_of_thin (thinNerve R) _ fun x => by
    change nerveEquiv x ≤ φ (nerveEquiv (nerveEquiv.symm ⊤))
    rw [Equiv.apply_symm_apply, htop]
    exact le_top
  map_mem_fibrations := by
    intros
    exact Set.mem_univ _
  map_mem_weakEquivalences := by
    intro x y p _ _ _ hw
    have hw' : vtx p.edge 0 = vtx p.edge 1 := hw
    change vtx ((nerveMap hφ.functor).app _ p.edge) 0 = vtx ((nerveMap hφ.functor).app _ p.edge) 1
    rw [← vtx_app, ← vtx_app, hw']
  isPullbackSquare_map := by
    intro x' x y' y f' v u f h τ₁ τ₂ hsq _ _ _
    refine isPullbackSquare_of_le (τ₁.map _) (τ₂.map _) fun z hz₁ hz₂ => ?_
    have e : nerveEquiv x' = min (nerveEquiv x) (nerveEquiv y') :=
      le_antisymm (le_min (rel_of_edge (thinNerve P) u) (rel_of_edge (thinNerve P) f'))
        (le_of_isPullbackSquare hsq _ (min_le_left _ _) (min_le_right _ _))
    change z ≤ φ (nerveEquiv x')
    rw [e]
    rcases le_total (nerveEquiv x) (nerveEquiv y') with hxy | hxy
    · rw [min_eq_left hxy]; exact hz₁
    · rw [min_eq_right hxy]; exact hz₂

/-- `ℕ∞ᵒᵈ ⟶ Fin 2`: `∞ ↦ 0`, finite `n ↦ 1`. -/
def clamp (a : ℕ∞ᵒᵈ) : Fin 2 := if OrderDual.ofDual a = ⊤ then 0 else 1

theorem clamp_monotone : Monotone clamp := by
  intro a b hab
  unfold clamp
  by_cases ha : OrderDual.ofDual a = ⊤
  · rw [if_pos ha]; exact Fin.zero_le _
  · have hb : OrderDual.ofDual b ≠ ⊤ := ne_top_of_le_ne_top ha hab
    rw [if_neg ha, if_neg hb]

theorem clamp_top : clamp ⊤ = ⊤ := by
  unfold clamp
  rw [if_neg (show OrderDual.ofDual (⊤ : ℕ∞ᵒᵈ) ≠ ⊤ from bot_ne_top)]
  rfl

/-- The family `n ↦ n` in `N(ℕ∞ᵒᵈ)`. -/
def enatFamily : nerve (Discrete ℕ) ⟶ nerve ℕ∞ᵒᵈ :=
  family (thinNerve ℕ∞ᵒᵈ) fun n : ℕ => vert (OrderDual.toDual (n : ℕ∞))

theorem nerveEquiv_enatFamily (k : (nerve (Discrete ℕ)) _⦋0⦌) :
    nerveEquiv (enatFamily.app _ k) = OrderDual.toDual ((nerveEquiv k).as : ℕ∞) := by
  rw [enatFamily, family_app]
  simp only [vert, Equiv.apply_symm_apply]

/-- Non-instance: `N(ℕ∞ᵒᵈ) ⟶ N(Fin 2)`, `∞ ↦ 0`, `n ↦ 1`, is left exact but does not preserve the
product `∞` of `n ↦ n`, so it is not homotopy continuous. -/
theorem isLeftExact_and_not_isHomotopyContinuous_clamp :
    (thinData (vert (⊤ : ℕ∞ᵒᵈ))).IsLeftExact (thinData (vert (⊤ : Fin 2)))
      (nerveMap clamp_monotone.functor) ∧
    ¬ FibrationData.IsHomotopyContinuous.{w} (thinData (vert (⊤ : ℕ∞ᵒᵈ)))
      (thinData (vert (⊤ : Fin 2))) (nerveMap clamp_monotone.functor) := by
  refine ⟨isLeftExact_monotone clamp clamp_monotone clamp_top, ?_⟩
  rintro ⟨-, h⟩
  have hbot : ∀ k, (thinNerve ℕ∞ᵒᵈ).R (nerveEquiv.symm ⊥) (enatFamily.app _ k) := fun k => by
    change nerveEquiv (nerveEquiv.symm (⊥ : ℕ∞ᵒᵈ)) ≤ _
    rw [Equiv.apply_symm_apply]
    exact bot_le
  have hc0 := coneApex_mkCone enatFamily (thinNerve ℕ∞ᵒᵈ) _ hbot
  generalize mkCone enatFamily (thinNerve ℕ∞ᵒᵈ) _ hbot = c at hc0
  have hc : IsLimitCone c := isLimitCone_of_thin _ (thinNerve ℕ∞ᵒᵈ) c fun w => by
    rw [hc0]
    change nerveEquiv (coneApex w) ≤ nerveEquiv (nerveEquiv.symm ⊥)
    rw [Equiv.apply_symm_apply]
    have hn (n : ℕ) : (n : ℕ∞) ≤ OrderDual.ofDual (nerveEquiv (coneApex w)) := by
      have h₂ : nerveEquiv (coneApex w) ≤ nerveEquiv (enatFamily.app _ (dvert n)) :=
        rel_coneApex (thinNerve ℕ∞ᵒᵈ) w _
      rw [nerveEquiv_enatFamily] at h₂
      simp only [dvert, Equiv.apply_symm_apply] at h₂
      exact OrderDual.le_toDual.1 h₂
    have htop : OrderDual.ofDual (nerveEquiv (coneApex w)) = ⊤ := by
      by_contra hne
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
      have h₃ := hn (m + 1)
      rw [← hm] at h₃
      exact absurd (Nat.cast_le.1 h₃) (by omega)
    exact le_of_eq htop
  obtain ⟨c', hapex, -, hc'⟩ := h ℕ enatFamily c
    (fun _ => isFibrant_thinData (thinNerve ℕ∞ᵒᵈ) rel_top _) hc
  have hone : ∀ k, (thinNerve (Fin 2)).R (nerveEquiv.symm 1)
      ((enatFamily ≫ nerveMap clamp_monotone.functor).app _ k) := fun k => by
    change nerveEquiv (nerveEquiv.symm (1 : Fin 2)) ≤ clamp (nerveEquiv (enatFamily.app _ k))
    rw [Equiv.apply_symm_apply, nerveEquiv_enatFamily]
    exact le_of_eq (show clamp _ = 1 from if_neg (ENat.natCast_ne_top _)).symm
  have hd0 := coneApex_mkCone _ (thinNerve (Fin 2)) _ hone
  generalize mkCone _ (thinNerve (Fin 2)) _ hone = d at hd0
  have h₅ : nerveEquiv (coneApex d) ≤ nerveEquiv (coneApex c') :=
    rel_apex_of_isLimitCone (thinNerve (Fin 2)) hc' d
  rw [hd0, hapex, hc0] at h₅
  change nerveEquiv (nerveEquiv.symm (1 : Fin 2)) ≤
    clamp (nerveEquiv (nerveEquiv.symm (⊥ : ℕ∞ᵒᵈ))) at h₅
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h₅
  have h₆ : clamp ⊥ = 0 := if_pos rfl
  rw [h₆] at h₅
  exact absurd h₅ (by decide)

/-- The identity is homotopy cocontinuous as soon as it is right exact. -/
theorem isHomotopyCocontinuous_id {X : SSet.{u}} (S : FibrationData X.op)
    (h : S.IsRightExact S (𝟙 X)) : FibrationData.IsHomotopyCocontinuous.{w} S S (𝟙 X) := by
  unfold FibrationData.IsHomotopyCocontinuous
  unfold FibrationData.IsRightExact at h
  rw [CategoryTheory.Functor.map_id] at h ⊢
  exact isHomotopyContinuous_id S h

/-- `N(Fin 2)` with initial object `0`, the invertible maps as weak equivalences, all maps as
cofibrations. -/
def allCof : FibrationData (nerve (Fin 2)).op := thinData (opObjEquiv.symm (vert 0))

/-- `N(Fin 2)` with initial object `0`, and only the invertible maps as cofibrations. -/
def isoCof : FibrationData (nerve (Fin 2)).op :=
  FibrationData.mk (opObjEquiv.symm (vert 0)) {s | vtx s 0 = vtx s 1}
    {s | vtx s 0 = vtx s 1}

/-- Non-instance: the identity `(N(Fin 2), all cofibrations) ⟶ (N(Fin 2), invertible
cofibrations)` preserves all coproducts but is not right exact, so it is not homotopy
cocontinuous. -/
theorem not_isHomotopyCocontinuous_id :
    ¬ FibrationData.IsHomotopyCocontinuous.{w} allCof isoCof (𝟙 (nerve (Fin 2))) := by
  intro h
  have h₁ := h.1
  rw [CategoryTheory.Functor.map_id] at h₁
  have hab : (thinOp (thinNerve (Fin 2))).R (opObjEquiv.symm (vert 1))
      (opObjEquiv.symm (vert 0)) := by
    change nerveEquiv (nerveEquiv.symm (0 : Fin 2)) ≤ nerveEquiv (nerveEquiv.symm (1 : Fin 2))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Fin.zero_le _
  have h₂ := h₁.map_mem_fibrations (thinEdge _ hab)
    (isFibrant_thinData (thinOp (thinNerve (Fin 2))) rel_bot_op _)
    (isFibrant_thinData (thinOp (thinNerve (Fin 2))) rel_bot_op _) (Set.mem_univ _)
  change vtx (thinEdge _ hab).edge 0 = vtx (thinEdge _ hab).edge 1 at h₂
  rw [(vtx_edge _).1, (vtx_edge _).2] at h₂
  have h₃ := congrArg (fun x => nerveEquiv (opObjEquiv x)) h₂
  simp only [Equiv.apply_symm_apply] at h₃
  exact absurd h₃ (by decide)

/-- The identity lies in `Hom_h*(C, C)` when it is left exact. -/
theorem diagramVertex_id_mem_homotopyContinuousFunctors {X : SSet.{u}} (S : FibrationData X)
    (h : S.IsLeftExact S (𝟙 X)) :
    diagramVertex (𝟙 X) ∈ (FibrationData.homotopyContinuousFunctors.{w} S S).obj (op ⦋0⦌) :=
  mem_fullSubcomplex_zero.2 ⟨𝟙 X, rfl, isHomotopyContinuous_id S h⟩

/-- The left exact functor `∞ ↦ 0`, `n ↦ 1` is not in `Hom_h*(N(ℕ∞ᵒᵈ), N(Fin 2))`. -/
theorem clamp_not_mem_homotopyContinuousFunctors :
    diagramVertex (nerveMap clamp_monotone.functor) ∉
      (FibrationData.homotopyContinuousFunctors.{w} (thinData (vert (⊤ : ℕ∞ᵒᵈ)))
        (thinData (vert (⊤ : Fin 2)))).obj (op ⦋0⦌) := fun hm => by
  obtain ⟨G, hG, hc⟩ := mem_fullSubcomplex_zero.1 hm
  rw [diagramVertex_injective hG] at hc
  exact isLeftExact_and_not_isHomotopyContinuous_clamp.2 hc

/-- The identity lies in `Hom_h!(C, C)` when it is right exact. -/
theorem diagramVertex_id_mem_homotopyCocontinuousFunctors {X : SSet.{u}}
    (S : FibrationData X.op) (h : S.IsRightExact S (𝟙 X)) :
    diagramVertex (𝟙 X) ∈ (FibrationData.homotopyCocontinuousFunctors.{w} S S).obj (op ⦋0⦌) :=
  mem_fullSubcomplex_zero.2 ⟨𝟙 X, rfl, isHomotopyCocontinuous_id S h⟩

/-- The identity `(N(Fin 2), all cofibrations) ⟶ (N(Fin 2), invertible cofibrations)` is not in
`Hom_h!`. -/
theorem id_not_mem_homotopyCocontinuousFunctors :
    diagramVertex (𝟙 (nerve (Fin 2))) ∉
      (FibrationData.homotopyCocontinuousFunctors.{w} allCof isoCof).obj (op ⦋0⦌) := fun hm => by
  obtain ⟨G, hG, hc⟩ := mem_fullSubcomplex_zero.1 hm
  rw [diagramVertex_injective hG] at hc
  exact not_isHomotopyCocontinuous_id hc

/-- `W_S` contains the weak equivalences of `C` and the maps of `S`. -/
theorem subset_cocontinuousLocalizeAt {X : SSet.{u}} (T : FibrationData X.op)
    (A : Set (X _⦋1⦌)) :
    T.weakEquivalences ⊆ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences ∧
      ∀ a ∈ A, opObjEquiv.symm a ∈
        (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences :=
  ⟨Set.subset_sInter fun _ hV => by obtain ⟨h, -⟩ := hV; exact h,
    fun a ha => Set.mem_sInter.2 fun _ hV => by obtain ⟨-, h, -⟩ := hV; exact h a ha⟩

/-- `W_S` has the 2-out-of-3 property. -/
theorem twoOutOfThree_cocontinuousLocalizeAt {X : SSet.{u}} (T : FibrationData X.op)
    (A : Set (X _⦋1⦌)) ⦃x y z : X.op _⦋0⦌⦄ ⦃f : Edge x y⦄ ⦃g : Edge y z⦄ ⦃h : Edge x z⦄
    (τ : Nonempty (Edge.CompStruct f g h)) :
    (f.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences →
      g.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences →
        h.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences) ∧
    (f.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences →
      h.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences →
        g.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences) ∧
    (g.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences →
      h.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences →
        f.edge ∈ (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences) := by
  refine ⟨fun h₁ h₂ => Set.mem_sInter.2 fun V hV => ?_,
    fun h₁ h₂ => Set.mem_sInter.2 fun V hV => ?_, fun h₁ h₂ => Set.mem_sInter.2 fun V hV => ?_⟩ <;>
  obtain ⟨-, -, hf, -⟩ := id hV
  · exact (hf.twoOutOfThree τ).1 (Set.mem_sInter.1 h₁ V hV) (Set.mem_sInter.1 h₂ V hV)
  · exact (hf.twoOutOfThree τ).2.1 (Set.mem_sInter.1 h₁ V hV) (Set.mem_sInter.1 h₂ V hV)
  · exact (hf.twoOutOfThree τ).2.2 (Set.mem_sInter.1 h₁ V hV) (Set.mem_sInter.1 h₂ V hV)

/-- `C_S` is homotopy cocomplete when `C` is. -/
theorem isHomotopyCocomplete_cocontinuousLocalizeAt {X : SSet.{u}} (T : FibrationData X.op)
    (A : Set (X _⦋1⦌)) (hT : FibrationData.IsHomotopyCocomplete.{w} T) :
    FibrationData.IsHomotopyCocomplete.{w} (FibrationData.cocontinuousLocalizeAt.{w} T A) where
  exists_isLimitCone := hT.exists_isLimitCone
  mem_fibrations := hT.mem_fibrations
  mem_weakEquivalences := by
    intro I _ p q f c d g hp hq hf hw hc hd hi
    refine Set.mem_sInter.2 fun V hV => ?_
    obtain ⟨-, -, -, hV'⟩ := id hV
    exact hV'.mem_weakEquivalences I p q f c d g hp hq hf
      (fun k => Set.mem_sInter.1 (hw k) V hV) hc hd hi

/-- Degenerate case: if `C` is already a homotopy `w`-cocomplete ∞-category with weak
equivalences and cofibrations (given by `T` on `X.op`) and `S ⊆ W`, then `W_S = W` (so `W_S` is
not `Set.univ` unless `W` is). -/
theorem cocontinuousLocalizeAt_eq_of_subset {X : SSet.{u}} (T : FibrationData X.op)
    (hT : T.IsFibrationCategory) (hT' : FibrationData.IsHomotopyCocomplete.{w} T)
    (A : Set (X _⦋1⦌)) (hA : ∀ a ∈ A, opObjEquiv.symm a ∈ T.weakEquivalences) :
    (FibrationData.cocontinuousLocalizeAt.{w} T A).weakEquivalences = T.weakEquivalences :=
  Set.Subset.antisymm (Set.sInter_subset_of_mem ⟨subset_rfl, hA, hT, hT'⟩)
    (subset_cocontinuousLocalizeAt T A).1

/-- `N(ℕᵒᵈ)` (finite limits, no infinite products) is not hereditary. -/
theorem not_isHereditary_natDual :
    ¬ FibrationData.IsHereditary.{w} (thinData (vert (⊤ : ℕᵒᵈ))) := fun h =>
  not_isHomotopyComplete_natDual h.isHomotopyComplete

/-- `N(Fin 2)` with no weak equivalences is not hereditary. -/
theorem not_isHereditary_empty :
    ¬ FibrationData.IsHereditary.{w}
      (FibrationData.mk (vert (⊤ : Fin 2)) ∅ Set.univ) := fun h =>
  not_isHomotopyComplete_empty h.isHomotopyComplete

theorem constDiagram_evalAt (K X : SSet.{u}) (k : K _⦋0⦌) :
    constDiagram K X ≫ evalAt X k = 𝟙 X := by
  rw [constDiagram, evalAt, comp_lift_assoc, comp_const, Category.comp_id,
    show lift (const k) (curry (snd K X)) = lift (const k) (𝟙 X) ≫ K ◁ curry (snd K X) by
      rw [lift_whiskerLeft, Category.id_comp],
    Category.assoc, ← uncurry_eq, uncurry_curry, lift_snd]

theorem evalAt_constDiagram_app (K X : SSet.{u}) (k : K _⦋0⦌) {n : ℕ} (x : X _⦋n⦌) :
    (evalAt X k).app _ ((constDiagram K X).app _ x) = x := by
  rw [← NatTrans.comp_app_apply, constDiagram_evalAt]
  rfl

/-- `N(Fin 3)`, final vertex `2`, all edges fibrations, and as weak equivalences every edge but
`0 ⟶ 2`: the degenerate edges, `0 ⟶ 1` and `1 ⟶ 2`. -/
def noCompData : FibrationData (nerve (Fin 3)) :=
  FibrationData.mk (vert (⊤ : Fin 3))
    {s | ¬ (nerveEquiv (vtx s 0) = 0 ∧ nerveEquiv (vtx s 1) = 2)} Set.univ

theorem mem_noCompData_iff {x y : Fin 3} (hxy : x ≤ y) :
    (nerve.edgeMk (homOfLE hxy)).edge ∈ noCompData.weakEquivalences ↔ ¬ (x = 0 ∧ y = 2) := by
  change ¬ (nerveEquiv (vtx (nerve.edgeMk (homOfLE hxy)).edge 0) = 0 ∧
    nerveEquiv (vtx (nerve.edgeMk (homOfLE hxy)).edge 1) = 2) ↔ _
  rw [(vtx_edge (nerve.edgeMk (homOfLE hxy))).1, (vtx_edge (nerve.edgeMk (homOfLE hxy))).2,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Non-instance for clause (iii): `N(Fin 3)`, final vertex `2`, all edges fibrations, every edge
but `0 ⟶ 2` a weak equivalence, is homotopy complete (infima exist, and if every `p k ⟶ q k`
avoids `0 ⟶ 2` then so does `inf p ⟶ inf q`) but not hereditary: 2-out-of-3 fails in
`Hom(N(PUnit), N(Fin 3))` for the constant diagrams on `0 ⟶ 1 ⟶ 2`, so clause (iii) fails at
`I = PUnit`. A definition reduced to clause (i) would accept it. -/
theorem isHomotopyComplete_and_not_isHereditary_noCompData :
    FibrationData.IsHomotopyComplete.{w} noCompData ∧
      ¬ FibrationData.IsHereditary.{w} noCompData := by
  refine ⟨⟨(isHomotopyComplete_completeLattice.{w} (Fin 3)).exists_isLimitCone,
    (isHomotopyComplete_completeLattice.{w} (Fin 3)).mem_fibrations, ?_⟩, fun h => ?_⟩
  · intro I _ p q f c d g _ _ _ hw hc hd _
    show ¬ (nerveEquiv (vtx g.edge 0) = 0 ∧ nerveEquiv (vtx g.edge 1) = 2)
    rw [(vtx_edge g).1, (vtx_edge g).2]
    rintro ⟨hc0, hd2⟩
    have hq (k : (nerve (Discrete I)) _⦋0⦌) : nerveEquiv (q.app _ k) = 2 := by
      have h : nerveEquiv (coneApex d) ≤ nerveEquiv (q.app _ k) := rel_coneApex (thinNerve _) d k
      rw [hd2] at h
      exact le_antisymm (Fin.le_last _) h
    have hp (k : (nerve (Discrete I)) _⦋0⦌) : (thinNerve (Fin 3)).R (vert 1) (p.app _ k) := by
      have h0 : nerveEquiv (p.app _ k) ≠ 0 := fun h0 => by
        have h : ¬ (nerveEquiv (vtx (f k).edge 0) = 0 ∧ nerveEquiv (vtx (f k).edge 1) = 2) :=
          hw k
        rw [(vtx_edge (f k)).1, (vtx_edge (f k)).2] at h
        exact h ⟨h0, hq k⟩
      change nerveEquiv (nerveEquiv.symm 1) ≤ _
      rw [Equiv.apply_symm_apply]
      omega
    have h := rel_apex_of_isLimitCone (thinNerve (Fin 3)) hc (mkCone p (thinNerve _) _ hp)
    change nerveEquiv (coneApex (mkCone p (thinNerve _) _ hp)) ≤ nerveEquiv (coneApex c) at h
    rw [coneApex_mkCone, hc0, Equiv.apply_symm_apply] at h
    exact absurd h (by decide)
  · have hF := h.isFibrationCategory_fibrewise PUnit
    have hmem {x y : Fin 3} (hxy : x ≤ y) (hw : ¬ (x = 0 ∧ y = 2)) :
        ((nerve.edgeMk (homOfLE hxy)).map (constDiagram (nerve PUnit) (nerve (Fin 3)))).edge ∈
          noCompData.fibrewiseWeakEquivalences (nerve PUnit) := fun k => by
      change (evalAt _ k).app _ ((constDiagram _ _).app _ (nerve.edgeMk (homOfLE hxy)).edge) ∈ _
      rw [evalAt_constDiagram_app]
      exact (mem_noCompData_iff hxy).2 hw
    have h02 : (0 : Fin 3) ≤ 2 := by decide
    have hne : ((nerve.edgeMk (homOfLE h02)).map
        (constDiagram (nerve PUnit) (nerve (Fin 3)))).edge ∉
          noCompData.fibrewiseWeakEquivalences (nerve PUnit) := fun hw => by
      have h := hw (vert PUnit.unit)
      change (evalAt _ _).app _ ((constDiagram _ _).app _ (nerve.edgeMk (homOfLE h02)).edge) ∈ _
        at h
      rw [evalAt_constDiagram_app, mem_noCompData_iff] at h
      exact h ⟨rfl, rfl⟩
    have τ : Nonempty (Edge.CompStruct (nerve.edgeMk (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))
        (nerve.edgeMk (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
        (nerve.edgeMk (homOfLE h02))) :=
      (nerve.nonempty_compStruct_iff _ _ _).2 (Subsingleton.elim _ _)
    exact hne ((hF.twoOutOfThree (τ.map fun τ => τ.map (constDiagram _ _))).1
      (hmem _ (by decide)) (hmem _ (by decide)))

end SSet.HomotopyCompleteSanity
