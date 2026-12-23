import Canon.ChainFactorization.HigherCentre.EndomorphismObject
import Canon.Lemmas.ChainFactorization.SelfCentre
import Canon.Lemmas.ChainFactorization.SmashInert
import Canon.Lemmas.InfinityCat.AltSliceOpposite
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.InertDegenerate
import Canon.Lemmas.InfinityCat.JoinFamiliesMonoidal
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.InertModules

/-!
# Centralizers in a join-semilattice
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat InfinityCat.JoinFam

noncomputable section

namespace ChainFactorization

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- The smash product of two pointed maps sends a pair to the pair of the images, where neither is
the base point. -/
theorem smash_map_eq_some_iff {B B' D D' : FinPtd.{u}} (φ : B ⟶ B') (ψ : D ⟶ D') (c : Fin B.card)
    (a : Fin D.card) (c' : Fin B'.card) (a' : Fin D'.card) :
    (FinPtd.smash.{u}.map ((φ, ψ) : (B, D) ⟶ (B', D')) : Fin _ → Option (Fin _))
        (finProdFinEquiv (c, a)) = some (finProdFinEquiv (c', a')) ↔
      φ c = some c' ∧ ψ a = some a' := by
  change (φ (finProdFinEquiv.symm (finProdFinEquiv (c, a))).1).bind (fun c' =>
    (ψ (finProdFinEquiv.symm (finProdFinEquiv (c, a))).2).map fun a' =>
      finProdFinEquiv (c', a')) = _ ↔ _
  rw [Equiv.symm_apply_apply]
  constructor
  · intro h
    obtain ⟨c₁, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a₁, ha, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
    exact ⟨hc, ha⟩
  · rintro ⟨hc, ha⟩
    rw [hc, ha]
    rfl

/-- A degenerate edge lies over an identity. -/
theorem app_σ_zero {C : SSet.{u}} (r : C ⟶ NFin.{u}) (x : C _⦋0⦌) :
    r.app _ (C.σ 0 x) = ComposableArrows.mk₁ (𝟙 (baseSet r x)) := by
  refine (σ_naturality_apply r 0 x).trans ?_
  exact (congrArg ((NFin.{u}).σ 0) ((ComposableArrows.ext₀ rfl :
    (r.app _ x : ComposableArrows FinPtd.{u} 0) = ComposableArrows.mk₀ (baseSet r x)))).trans
      (nerve.σ₀_mk₀_eq _)

/-- The pointed finite sets at the ends of an edge. -/
theorem baseSet_δ {C : SSet.{u}} {r : C ⟶ NFin.{u}} (e : C _⦋1⦌) {B B' : FinPtd.{u}} {φ : B ⟶ B'}
    (hφ : r.app _ e = ComposableArrows.mk₁ φ) :
    baseSet r (C.δ 1 e) = B ∧ baseSet r (C.δ 0 e) = B' := by
  unfold baseSet
  rw [δ_naturality_apply, δ_naturality_apply, hφ]
  exact ⟨rfl, rfl⟩

namespace JoinFam

variable {C E : SSet.{u}} {r : C ⟶ NFin.{u}} {p : E ⟶ NFin.{u}}

/-- Along a pair of edges the values of a functor of two variables increase, and its value there is
coCartesian if and only if the values at the target are the joins of those at the source. -/
theorem memOr_pair (G : C ⊗ E ⟶ nerve (JoinFam L)) (hG : G ≫ proj L = smashProj r p)
    (e : C _⦋1⦌) (e' : E _⦋1⦌) {B B' D D' : FinPtd.{u}} (φ : B ⟶ B') (ψ : D ⟶ D')
    (hφ : r.app _ e = ComposableArrows.mk₁ φ) (hψ : p.app _ e' = ComposableArrows.mk₁ ψ) :
    (∀ (c : Fin B.card) (a : Fin D.card) (c' : Fin B'.card) (a' : Fin D'.card),
        φ c = some c' → ψ a = some a' →
        memOr (vertexFam (G.app (op ⦋0⦌) (C.δ 1 e, E.δ 1 e'))) ⊥ (finProdFinEquiv (c, a)) ≤
          memOr (vertexFam (G.app (op ⦋0⦌) (C.δ 0 e, E.δ 0 e'))) ⊥ (finProdFinEquiv (c', a'))) ∧
      (IsCoCartesianEdge (proj L) (G.app _ (e, e')) ↔
        ∀ (c' : Fin B'.card) (a' : Fin D'.card) (l : L),
        (∀ (c : Fin B.card) (a : Fin D.card), φ c = some c' → ψ a = some a' →
          memOr (vertexFam (G.app (op ⦋0⦌) (C.δ 1 e, E.δ 1 e'))) ⊥ (finProdFinEquiv (c, a)) ≤ l) →
        memOr (vertexFam (G.app (op ⦋0⦌) (C.δ 0 e, E.δ 0 e'))) ⊥
          (finProdFinEquiv (c', a')) ≤ l) := by
  have hidx : (smashProj r p).app (op ⦋1⦌) (e, e') = ComposableArrows.mk₁
      (FinPtd.smash.{u}.map ((φ, ψ) : (B, D) ⟶ (B', D'))) := by
    change Functor.prod' (r.app _ e) (p.app _ e') ⋙ FinPtd.smash = _
    rw [hφ, hψ]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨h₁, h₂⟩ := memOr_edge_iff G hG (e, e') _ hidx
  refine ⟨fun c a c' a' hc ha => h₁ _ _ ((smash_map_eq_some_iff φ ψ c a c' a').2 ⟨hc, ha⟩),
    h₂.trans ⟨fun h c' a' l hl => h _ l fun x hx => ?_, fun h y l hl => ?_⟩⟩
  · obtain ⟨⟨c, a⟩, rfl⟩ := finProdFinEquiv.surjective x
    have := (smash_map_eq_some_iff φ ψ c a c' a').1 hx
    exact hl c a this.1 this.2
  · obtain ⟨⟨c', a'⟩, rfl⟩ := finProdFinEquiv.surjective y
    exact h c' a' l fun c a hc ha => hl _ ((smash_map_eq_some_iff φ ψ c a c' a').2 ⟨hc, ha⟩)

/-- A functor of two variables over the smash product exists with any given values that increase
along the pairs of members. -/
theorem exists_pairMap (r : C ⟶ NFin.{u}) (p : E ⟶ NFin.{u}) (val : C _⦋0⦌ → E _⦋0⦌ → ℕ → ℕ → L)
    (h : ∀ {Δ : SimplexCategoryᵒᵖ} (x : C.obj Δ) (s : E.obj Δ) (i j : Fin (Δ.unop.len + 1))
      (f : i ⟶ j)
      (c : Fin ((r.app Δ x : ComposableArrows FinPtd.{u} Δ.unop.len).obj i).card)
      (a : Fin ((p.app Δ s : ComposableArrows FinPtd.{u} Δ.unop.len).obj i).card)
      (c' : Fin ((r.app Δ x : ComposableArrows FinPtd.{u} Δ.unop.len).obj j).card)
      (a' : Fin ((p.app Δ s : ComposableArrows FinPtd.{u} Δ.unop.len).obj j).card),
      (r.app Δ x : ComposableArrows FinPtd.{u} Δ.unop.len).map f c = some c' →
      (p.app Δ s : ComposableArrows FinPtd.{u} Δ.unop.len).map f a = some a' →
        val (C.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op x)
            (E.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op s) c a ≤
          val (C.map (SimplexCategory.const ⦋0⦌ Δ.unop j).op x)
            (E.map (SimplexCategory.const ⦋0⦌ Δ.unop j).op s) c' a') :
    ∃ G : C ⊗ E ⟶ nerve (JoinFam L), G ≫ proj L = smashProj r p ∧
      ∀ x s (c : Fin (baseSet r x).card) (a : Fin (baseSet p s).card),
        memOr (vertexFam (G.app (op ⦋0⦌) (x, s))) ⊥ (finProdFinEquiv (c, a)) = val x s c a := by
  let mem : (C ⊗ E) _⦋0⦌ → ℕ → L := fun y m =>
    val y.1 y.2 (m / (baseSet p y.2).card) (m % (baseSet p y.2).card)
  have hmem (x s) {k n : ℕ} (hn : (baseSet p s).card = n) (c : Fin k) (a : Fin n) :
      mem (x, s) (finProdFinEquiv (c, a)) = val x s c a := by
    subst hn
    have e := finProdFinEquiv.symm_apply_apply (c, a)
    exact congrArg₂ (val x s) (congrArg (fun z => (z.1 : ℕ)) e) (congrArg (fun z => (z.2 : ℕ)) e)
  have hn {Δ : SimplexCategoryᵒᵖ} (s : E.obj Δ) (i : Fin (Δ.unop.len + 1)) :
      (baseSet p (E.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op s)).card =
        ((p.app Δ s : ComposableArrows FinPtd.{u} Δ.unop.len).obj i).card := by
    unfold baseSet
    rw [NatTrans.naturality_apply]
    rfl
  have hm {Δ : SimplexCategoryᵒᵖ} (y : (C ⊗ E).obj Δ) (i j : Fin (Δ.unop.len + 1)) (f : i ⟶ j)
      (z : Fin (((smashProj r p).app Δ y : ComposableArrows FinPtd.{u} Δ.unop.len).obj i).card)
      (z' : Fin (((smashProj r p).app Δ y : ComposableArrows FinPtd.{u} Δ.unop.len).obj j).card)
      (hz : ((smashProj r p).app Δ y : ComposableArrows FinPtd.{u} Δ.unop.len).map f z = some z') :
      vertexValues mem y i z ≤ vertexValues mem y j z' := by
    obtain ⟨x, s⟩ := y
    obtain ⟨⟨c, a⟩, rfl⟩ := finProdFinEquiv.surjective z
    obtain ⟨⟨c', a'⟩, rfl⟩ := finProdFinEquiv.surjective z'
    have hz' := (smash_map_eq_some_iff
      ((r.app Δ x : ComposableArrows FinPtd.{u} Δ.unop.len).map f)
      ((p.app Δ s : ComposableArrows FinPtd.{u} Δ.unop.len).map f) c a c' a').1 hz
    exact le_of_eq_of_le (hmem _ _ (hn s i) c a) (le_of_le_of_eq
      (h x s i j f c a c' a' hz'.1 hz'.2) (hmem _ _ (hn s j) c' a').symm)
  refine ⟨liftMap (smashProj r p) mem hm, liftMap_comp_proj _ _ _, fun x s c a => ?_⟩
  refine (congrArg (fun X => memOr X ⊥ _)
    (vertexFam_liftMap (smashProj r p) mem hm (x, s))).trans ?_
  exact (dif_pos (finProdFinEquiv (c, a)).2).trans (hmem x s rfl c a)

end JoinFam

section Transport

/-- The ends of the edge of a cylinder over a vertex. -/
theorem δ_cylinderEdge {E : SSet.{u}} (l : E _⦋0⦌) :
    (E ⊗ Δ[1]).δ 1 (yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]))) = ι₀.app _ l ∧
      (E ⊗ Δ[1]).δ 0 (yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]))) = ι₁.app _ l := by
  have h (r : ⦋0⦌ ⟶ ⦋0⦌) : E.map r.op l = l := by
    rw [Subsingleton.elim r (𝟙 _), op_id, Functor.map_id_apply]
  have h' (i : Fin 2) :
      E.map (SimplexCategory.δ i).op (E.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op l) = l := by
    rw [← Functor.map_comp_apply, ← op_comp]
    exact h _
  refine ⟨Prod.ext (h' 1) (stdSimplex.objEquiv.injective ?_),
    Prod.ext (h' 0) (stdSimplex.objEquiv.injective ?_)⟩ <;> ext i <;> fin_cases i <;> rfl

variable {O : SSet.{u}} {p : O ⟶ NFin.{u}} {A : O ⟶ nerve (JoinFam L)}

/-- The values of `A` at an object, carried along the arrows out of that object. -/
theorem exists_carried (hA : A ≫ JoinFam.proj L = p) (X : O _⦋0⦌) :
    ∃ T : altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ⟶ nerve (JoinFam L),
      T ≫ JoinFam.proj L = altSlice.forget _ ≫ p ∧
      (∀ e, IsCoCartesianEdge (JoinFam.proj L) (T.app _ e)) ∧
      (∀ l (m : ℕ), JoinFam.memOr (JoinFam.vertexFam (T.app _ l)) ⊥ m ≤
          JoinFam.memOr (JoinFam.vertexFam (A.app _ ((altSlice.forget _).app _ l))) ⊥ m) ∧
      ∀ m : ℕ, JoinFam.memOr (JoinFam.vertexFam (A.app _ X)) ⊥ m ≤
        JoinFam.memOr (JoinFam.vertexFam (T.app _ (identityArrow X))) ⊥ m := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨G, hG, hG₀, hGc⟩ := (isCoCartesianFibration_proj (L := L)).exists_coCartesian_homotopy
    (SSet.const (A.app _ X)) (altSlice.cylinder X ≫ p) (by
      rw [← Category.assoc, altSlice.ι₀_cylinder, const_comp, const_comp, ← hA]
      rfl)
  have hA' : (altSlice.cylinder X ≫ A) ≫ JoinFam.proj L = altSlice.cylinder X ≫ p := by
    rw [Category.assoc, hA]
  have start (l) : G.app _ (ι₀.app (op ⦋0⦌) l) = A.app _ X := by
    refine (congrArg (fun f => f.app (op ⦋0⦌) l) hG₀).trans ?_
    exact SSet.const_app_vertex _ _
  have start' (l) : (altSlice.cylinder X ≫ A).app _ (ι₀.app (op ⦋0⦌) l) = A.app _ X := by
    refine (congrArg (fun f => (f ≫ A).app (op ⦋0⦌) l) altSlice.ι₀_cylinder).trans ?_
    exact congrArg (A.app _) (SSet.const_app_vertex _ _)
  have stop' (l) : (altSlice.cylinder X ≫ A).app _ (ι₁.app (op ⦋0⦌) l) =
      A.app _ ((altSlice.forget _).app _ l) :=
    congrArg (fun f => (f ≫ A).app (op ⦋0⦌) l) altSlice.ι₁_cylinder
  have hT : (ι₁ ≫ G) ≫ JoinFam.proj L = altSlice.forget _ ≫ p := by
    rw [Category.assoc, hG, ← Category.assoc, altSlice.ι₁_cylinder]
  refine ⟨ι₁ ≫ G, hT, fun e => ?_, fun l m => ?_, fun m => ?_⟩
  · refine isCoCartesianEdge_app_end (isCoCartesianFibration_proj (L := L)).1 G e ?_ hGc
    rw [hG₀]
    refine (congrArg (IsCoCartesianEdge _) ?_).mp
      (isCoCartesianEdge_σ_zero (isCoCartesianFibration_proj (L := L)).1 (A.app _ X))
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (nerve (JoinFam L)).map r.op (A.app _ X))
      (Subsingleton.elim _ _)
  · obtain ⟨B, B', φ, hφ⟩ := ComposableArrows.mk₁_surjective
      ((altSlice.cylinder X ≫ p).app _ (yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]))) :
        ComposableArrows FinPtd.{u} 1)
    have h := (JoinFam.memOr_edge_iff G hG _ φ hφ).2.1 (hGc l)
    have h' := (JoinFam.memOr_edge_iff _ hA' _ φ hφ).1
    rw [(δ_cylinderEdge l).1, (δ_cylinderEdge l).2, start'] at h'
    rw [(δ_cylinderEdge l).1, (δ_cylinderEdge l).2, start] at h
    have hB : baseSet (altSlice.forget _ ≫ p) l = B' := by
      have e := δ_naturality_apply (altSlice.cylinder X ≫ p) 0
        (yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1])))
      rw [(δ_cylinderEdge l).2, hφ] at e
      refine congrArg (fun y : ComposableArrows FinPtd.{u} 0 => y.obj 0) (Eq.trans ?_ e)
      exact congrArg (fun f => (f ≫ p).app (op ⦋0⦌) l) altSlice.ι₁_cylinder.symm
    subst hB
    by_cases hm : m < (baseSet (altSlice.forget _ ≫ p) l).card
    · refine h ⟨m, hm⟩ _ fun x hx => (h' x ⟨m, hm⟩ hx).trans (le_of_eq ?_)
      rw [stop']
    · refine le_of_eq_of_le (dif_neg fun hm' => hm (lt_of_lt_of_eq hm' ?_)) bot_le
      exact congrArg (fun f => ((f.app (op ⦋0⦌) l : ComposableArrows FinPtd.{u} 0).obj 0).card) hT
  · have hφ : (altSlice.cylinder X ≫ p).app _
        (yonedaEquiv (lift (SSet.const (identityArrow X)) (𝟙 Δ[1]))) =
          ComposableArrows.mk₁ (𝟙 (baseSet p X)) := by
      have e : (altSlice.cylinder X).app _
          (yonedaEquiv (lift (SSet.const (identityArrow X)) (𝟙 Δ[1]))) = O.σ 0 X := by
        exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => O.map r.op X) (Subsingleton.elim _ _)
      exact (congrArg (p.app _) e).trans (app_σ_zero p X)
    by_cases hm : m < (baseSet p X).card
    · have h := (JoinFam.memOr_edge_iff G hG _ _ hφ).1 ⟨m, hm⟩ ⟨m, hm⟩ rfl
      rwa [(δ_cylinderEdge _).1, (δ_cylinderEdge _).2, start] at h
    · refine le_of_eq_of_le (dif_neg fun hm' => hm (lt_of_lt_of_eq hm' ?_)) bot_le
      exact congrArg (fun f => ((f.app (op ⦋0⦌) X : ComposableArrows FinPtd.{u} 0).obj 0).card) hA

end Transport

section Endomorphisms

variable {O : SSet.{u}} {p : O ⟶ NFin.{u}} {A : O ⟶ nerve (JoinFam L)}

/-- The map of `pointedModules` to the nerve of pointed finite sets. -/
abbrev pointedModules.proj : (pointedModules.{u} : SSet.{u}) ⟶ NFin.{u} :=
  pointedModules.ι ≫ moduleOperad.proj

/-- A member of an object of `pointedModules` is marked if its point is. -/
def IsMarked (w : (pointedModules.{u} : SSet.{u}) _⦋0⦌) (c : ℕ) : Prop :=
  hasPoint (fun Y => Y.points.2) (nerveEquiv w.1.1) c

/-- A marked member comes from a marked member. -/
theorem exists_isMarked (e : (pointedModules.{u} : SSet.{u}) _⦋1⦌) {B B' : FinPtd.{u}} {φ : B ⟶ B'}
    (hφ : pointedModules.proj.app _ e = ComposableArrows.mk₁ φ) (c' : Fin B'.card)
    (h : IsMarked ((pointedModules : SSet.{u}).δ 0 e) c') :
    ∃ c, φ c = some c' ∧ IsMarked ((pointedModules : SSet.{u}).δ 1 e) c := by
  obtain ⟨P, Q, f, hf⟩ := ComposableArrows.mk₁_surjective
    (e.1.1 : ComposableArrows ModuleFamily.{u} 1)
  have hP : ((pointedModules : SSet.{u}).δ 1 e).1.1 = nerveEquiv.symm P :=
    (congrArg ((nerve ModuleFamily.{u}).δ 1) hf).trans (ComposableArrows.ext₀ rfl)
  have hQ : ((pointedModules : SSet.{u}).δ 0 e).1.1 = nerveEquiv.symm Q :=
    (congrArg ((nerve ModuleFamily.{u}).δ 0) hf).trans (ComposableArrows.ext₀ rfl)
  unfold IsMarked at h ⊢
  rw [hP]
  rw [hQ] at h
  have h' : ComposableArrows.mk₁ f ⋙ ModuleFamily.indexFunctor = ComposableArrows.mk₁ φ := by
    rw [← hf]
    exact hφ
  obtain rfl : FinPtd.of P.card = B :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 1 => y.obj 0) h'
  obtain rfl : FinPtd.of Q.card = B' :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 1 => y.obj 1) h'
  obtain rfl : f.1.2 = φ := by
    have h₁ : ComposableArrows.mk₁ (ModuleFamily.indexFunctor.map f) =
        ComposableArrows.mk₁ f ⋙ ModuleFamily.indexFunctor :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ((mk₁_eq_mk₁_iff (ModuleFamily.indexFunctor.map f) φ).1 (h₁.trans h')).2.2.trans
      ((Category.id_comp _).trans (Category.comp_id _))
  obtain ⟨j, hj, hjc⟩ := h
  obtain ⟨a, ha, i, hi, hia⟩ := ModuleFamily.exists_marked f hj
  exact ⟨a, ha.trans (congrArg some (Fin.ext hjc)), i, hi, congrArg Fin.val hia⟩

variable {X : O _⦋0⦌} {T : altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ⟶ nerve (JoinFam L)}

open Classical in
/-- A family of values that is carried along the arrows out of `X` and is at most `A` acts on
`A`. -/
theorem exists_selfActions (hA : IsOperadMap p (JoinFam.proj L) A)
    (hT : T ≫ JoinFam.proj L = altSlice.forget _ ≫ p)
    (hTc : ∀ e, IsCoCartesianEdge (JoinFam.proj L) (T.app _ e))
    (hTA : ∀ l (m : ℕ), JoinFam.memOr (JoinFam.vertexFam (T.app _ l)) ⊥ m ≤
      JoinFam.memOr (JoinFam.vertexFam (A.app _ ((altSlice.forget _).app _ l))) ⊥ m) :
    ∃ z : (selfActions p (JoinFam.proj L) A X : SSet.{u}) _⦋0⦌,
      ∀ w l (c : Fin (baseSet pointedModules.proj w).card)
        (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card),
        JoinFam.memOr (JoinFam.vertexFam (((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌) (w, l))) ⊥
          (finProdFinEquiv (c, a)) = if IsMarked w c then
            JoinFam.memOr (JoinFam.vertexFam (A.app _ ((altSlice.forget _).app _ l))) ⊥ a
          else JoinFam.memOr (JoinFam.vertexFam (T.app _ l)) ⊥ a := by
  have hA' : (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ A) ≫ JoinFam.proj L =
      altSlice.forget _ ≫ p := by
    rw [Category.assoc, hA.1]
  obtain ⟨G, hG, hval⟩ := JoinFam.exists_pairMap pointedModules.proj
    (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p)
    (fun w l c a => if IsMarked w c then
      JoinFam.memOr (JoinFam.vertexFam (A.app _ ((altSlice.forget _).app _ l))) ⊥ a
      else JoinFam.memOr (JoinFam.vertexFam (T.app _ l)) ⊥ a) (fun x s i j f c a c' a' hc ha => by
    have h₁ := JoinFam.memOr_le _ hA' ⊥ s i j f a a' ha
    have h₂ := JoinFam.memOr_le _ hT ⊥ s i j f a a' ha
    have h₃ : IsMarked ((pointedModules : SSet.{u}).map (SimplexCategory.const ⦋0⦌ _ i).op x) c →
        IsMarked ((pointedModules : SSet.{u}).map (SimplexCategory.const ⦋0⦌ _ j).op x) c' :=
      hasPoint_map isSelection_marked ((x.1.1 : ComposableArrows ModuleFamily.{u} _).map f) c c' hc
    dsimp only
    by_cases h : IsMarked ((pointedModules : SSet.{u}).map (SimplexCategory.const ⦋0⦌ _ i).op x) c
    · rw [if_pos h, if_pos (h₃ h)]
      exact h₁
    · rw [if_neg h]
      refine h₂.trans ?_
      split_ifs with h'
      · exact hTA _ _
      · exact le_rfl)
  have hval' (w l) {B D : FinPtd.{u}} (hB : baseSet pointedModules.proj w = B)
      (hD : baseSet (altSlice.forget _ ≫ p) l = D) (c : Fin B.card) (a : Fin D.card) :
      JoinFam.memOr (JoinFam.vertexFam (G.app (op ⦋0⦌) (w, l))) ⊥ (finProdFinEquiv (c, a)) =
        if IsMarked w c then
          JoinFam.memOr (JoinFam.vertexFam (A.app _ ((altSlice.forget _).app _ l))) ⊥ a
        else JoinFam.memOr (JoinFam.vertexFam (T.app _ l)) ⊥ a := by
    subst hB hD
    exact hval w l c a
  refine ⟨⟨homVertexEquiv _ _ G, ⟨⟨?_, ?_⟩, ?_⟩⟩, fun w l c a => ?_⟩
  · exact (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) hG)
  · refine (vertex_mem_fullSubcomplex_iff _).2 ⟨fun e l he hl => ?_, fun w hw l => ?_⟩
    · refine (congrArg (fun F => IsInertEdgeOver (JoinFam.proj L) (F.app _ (e, l)))
        (Equiv.symm_apply_apply _ G)).mpr ⟨?_, ?_⟩
      · refine (congrArg (fun F => NFin.IsInertEdge (F.app _ (e, l))) hG).mpr ?_
        exact isInertEdge_smashProj pointedModules.proj (altSlice.forget _ ≫ p) he.1 hl.1
      obtain ⟨B, B', φ, hφ⟩ := ComposableArrows.mk₁_surjective
        (pointedModules.proj.app _ e : ComposableArrows FinPtd.{u} 1)
      obtain ⟨D, D', ψ, hψ⟩ := ComposableArrows.mk₁_surjective
        ((altSlice.forget _ ≫ p).app _ l : ComposableArrows FinPtd.{u} 1)
      refine (JoinFam.memOr_pair G hG e l φ ψ hφ hψ).2.2 fun c' a' b hb => ?_
      rw [hval' _ _ (baseSet_δ e hφ).2 (baseSet_δ l hψ).2]
      have hb' (c : Fin B.card) (a : Fin D.card) (hc : φ c = some c') (ha : ψ a = some a') :=
        (hval' _ _ (baseSet_δ e hφ).1 (baseSet_δ l hψ).1 c a).symm.trans_le (hb c a hc ha)
      split_ifs with h
      · obtain ⟨c, hc, hm⟩ := exists_isMarked e hφ c' h
        refine ((JoinFam.memOr_edge_iff _ hA' l ψ hψ).2.1 (hA.2 _ hl).2) a' b fun a ha => ?_
        exact (if_pos hm).symm.trans_le (hb' c a hc ha)
      · obtain ⟨c, hc, -⟩ : ∃ c, φ c = some c' ∧ ∀ x, φ x = some c' → x = c :=
          ((congrArg NFin.IsInertEdge hφ).mp he.1 : FinPtd.IsInert φ) c'
        refine ((JoinFam.memOr_edge_iff _ hT l ψ hψ).2.1 (hTc l)) a' b fun a ha => ?_
        refine le_trans ?_ (hb' c a hc ha)
        split_ifs
        exacts [hTA _ _, le_rfl]
    · refine (congrArg (fun F => IsCoCartesianEdge (JoinFam.proj L) (F.app (op ⦋1⦌)
        ((pointedModules : SSet.{u}).σ 0 w, l))) (Equiv.symm_apply_apply _ G)).mpr ?_
      obtain ⟨D, D', ψ, hψ⟩ := ComposableArrows.mk₁_surjective
        ((altSlice.forget _ ≫ p).app _ l : ComposableArrows FinPtd.{u} 1)
      have hw' (c : ℕ) : ¬ IsMarked w c := fun ⟨i, hi, _⟩ => Set.notMem_empty i (hw ▸ hi)
      have e₁ : (pointedModules : SSet.{u}).δ 1 ((pointedModules : SSet.{u}).σ 0 w) = w :=
        δ_comp_σ_succ_apply (i := 0) w
      have e₀ : (pointedModules : SSet.{u}).δ 0 ((pointedModules : SSet.{u}).σ 0 w) = w :=
        δ_comp_σ_self_apply (i := 0) w
      refine (JoinFam.memOr_pair G hG _ l _ ψ (app_σ_zero _ w) hψ).2.2 fun c' a' b hb => ?_
      rw [e₀, hval' w _ rfl (baseSet_δ l hψ).2, if_neg (hw' _)]
      refine ((JoinFam.memOr_edge_iff _ hT l ψ hψ).2.1 (hTc l)) a' b fun a ha => ?_
      have h := hb c' a rfl ha
      rwa [e₁, hval' w _ rfl (baseSet_δ l hψ).1, if_neg (hw' _)] at h
  · refine (vertex_mem_fibre_iff _ _ _).2 (JoinFam.symm_injective ?_)
    refine (homVertexEquiv_symm_pre_app _ _).trans
      (Eq.trans ?_ (Equiv.symm_apply_apply _ _).symm)
    refine (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ G)).trans ?_
    have hπ : lift (SSet.const pointedModules.module) (𝟙 _) ≫ smashProj pointedModules.proj
        (altSlice.forget (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ≫ p) = altSlice.forget _ ≫ p := by
      refine Eq.trans ?_ (moduleInclusion_comp_smashProj _)
      ext Δ x
      rfl
    have hm : (lift (SSet.const pointedModules.module) (𝟙 _) ≫ G) ≫ JoinFam.proj L =
        altSlice.forget _ ≫ p := by
      rw [Category.assoc, hG, hπ]
    refine JoinFam.hom_ext (hm.trans hA'.symm) fun l => ComposableArrows.ext₀ ?_
    have card {F : altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O) ⟶ nerve (JoinFam L)}
        (hF : F ≫ JoinFam.proj L = altSlice.forget _ ≫ p) :
        (JoinFam.vertexFam (F.app _ l)).card = (baseSet (altSlice.forget _ ≫ p) l).card :=
      congrArg (fun f => ((f.app (op ⦋0⦌) l : ComposableArrows FinPtd.{u} 0).obj 0).card) hF
    refine JoinFam.ext_memOr (card hm) (card hA') ⊥ fun a => ?_
    have h := hval' pointedModules.module l (B := FinPtd.of 1) rfl rfl (0 : Fin 1) a
    rw [if_pos ⟨(0 : Fin 1), Set.mem_univ _, rfl⟩] at h
    refine Eq.trans ?_ h
    exact congrArg (JoinFam.memOr _ ⊥) (by simp [finProdFinEquiv])
  · rw [Equiv.symm_apply_apply]
    exact hval w l c a

/-- The algebra colour `𝔞`, an object with at most one point of each colour. -/
def pointedModules.algebra : (pointedModules.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨⟨nerveEquiv.symm ModuleFamily.algebra, (vertex_mem_fullSubcomplex_iff _).2
    ⟨fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _,
      fun _ => ⟨(0 : Fin 1), Subsingleton.elim (α := Fin 1) _ _⟩⟩⟩,
    (vertex_mem_fullSubcomplex_iff _).2 fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩

/-- The object `𝔞𝔪` with one point of each colour. -/
def pointedModules.pair : (pointedModules.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨⟨nerveEquiv.symm ModuleFamily.actingPair, (vertex_mem_fullSubcomplex_iff _).2
      Function.bijective_id⟩,
    (vertex_mem_fullSubcomplex_iff _).2
      (by decide : ∀ i j : Fin 2, (i = 1 ↔ j = 1) → i = j)⟩

/-- Between objects of `pointedModules` there is an edge for each morphism of families. -/
theorem pointedModules.exists_edge (w w' : (pointedModules.{u} : SSet.{u}) _⦋0⦌)
    (f : nerveEquiv w.1.1 ⟶ nerveEquiv w'.1.1) :
    ∃ e : (pointedModules.{u} : SSet.{u}) _⦋1⦌, (pointedModules : SSet.{u}).δ 1 e = w ∧
      (pointedModules : SSet.{u}).δ 0 e = w' ∧ e.1.1 = ComposableArrows.mk₁ f := by
  let ε : Edge w.1.1 w'.1.1 := Edge.mk (ComposableArrows.mk₁ f : ComposableArrows _ 1)
    (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  have h := mem_fullSubcomplex_of_edge ε ((vertex_mem_fullSubcomplex_iff _).1 w.1.2)
    ((vertex_mem_fullSubcomplex_iff _).1 w'.1.2)
  let ε' : Edge w.1 w'.1 := Edge.mk ⟨ε.edge, h⟩ (Subtype.ext ε.src_eq) (Subtype.ext ε.tgt_eq)
  exact ⟨⟨ε'.edge, mem_fullSubcomplex_of_edge ε' ((vertex_mem_fullSubcomplex_iff _).1 w.2)
    ((vertex_mem_fullSubcomplex_iff _).1 w'.2)⟩, Subtype.ext ε'.src_eq, Subtype.ext ε'.tgt_eq, rfl⟩

/-- Values of an action increase along a morphism of families, and the value at the target is the
join of those at the source where the morphism goes to a coCartesian edge. -/
theorem memOr_along {E : SSet.{u}} {p' : E ⟶ NFin.{u}}
    {F : (pointedModules.{u} : SSet.{u}) ⊗ E ⟶ nerve (JoinFam L)}
    (hF : F ≫ JoinFam.proj L = smashProj pointedModules.proj p')
    {w w' : (pointedModules.{u} : SSet.{u}) _⦋0⦌} (f : nerveEquiv w.1.1 ⟶ nerveEquiv w'.1.1)
    (l : E _⦋0⦌) (a : Fin (baseSet p' l).card) :
    (∀ (c : Fin (nerveEquiv w.1.1).card) (c' : Fin (nerveEquiv w'.1.1).card), f.1.2 c = some c' →
      JoinFam.memOr (JoinFam.vertexFam (F.app (op ⦋0⦌) (w, l))) ⊥ (finProdFinEquiv (c, a)) ≤
        JoinFam.memOr (JoinFam.vertexFam (F.app (op ⦋0⦌) (w', l))) ⊥ (finProdFinEquiv (c', a))) ∧
      ((∀ e : (pointedModules.{u} : SSet.{u}) _⦋1⦌, e.1.1 = ComposableArrows.mk₁ f →
        IsCoCartesianEdge (JoinFam.proj L) (F.app (op ⦋1⦌) (e, E.σ 0 l))) →
        ∀ (c' : Fin (nerveEquiv w'.1.1).card) (b : L), (∀ c, f.1.2 c = some c' →
          JoinFam.memOr (JoinFam.vertexFam (F.app (op ⦋0⦌) (w, l))) ⊥
            (finProdFinEquiv (c, a)) ≤ b) →
        JoinFam.memOr (JoinFam.vertexFam (F.app (op ⦋0⦌) (w', l))) ⊥
          (finProdFinEquiv (c', a)) ≤ b) := by
  obtain ⟨e, he₁, he₀, he⟩ := pointedModules.exists_edge w w' f
  have hφ : pointedModules.proj.app _ e =
      ComposableArrows.mk₁ (ModuleFamily.indexFunctor.map f) :=
    (congrArg (moduleEnvelope.app _) he).trans
      (CategoryTheory.nerveMap_app_mk₁ ModuleFamily.indexFunctor f)
  obtain ⟨h₁, h₂⟩ := JoinFam.memOr_pair F hF e (E.σ 0 l) _ _ hφ (app_σ_zero p' l)
  have e₁ : E.δ 1 (E.σ 0 l) = l := δ_comp_σ_succ_apply (i := 0) l
  have e₀ : E.δ 0 (E.σ 0 l) = l := δ_comp_σ_self_apply (i := 0) l
  rw [he₁, he₀, e₁, e₀] at h₁ h₂
  refine ⟨fun c c' hc => h₁ c a c' a hc rfl,
    fun h c' b hb => h₂.1 (h e he) c' a b fun c a' hc ha => ?_⟩
  obtain rfl : a' = a := Option.some_injective _ ha
  exact hb c hc

/-- A member of an object of `pointedModules` projects to its colour. -/
theorem pointedModules.exists_toColour (w : (pointedModules.{u} : SSet.{u}) _⦋0⦌)
    (c : Fin (nerveEquiv w.1.1).card) :
    (IsMarked w c → ∃ f : nerveEquiv w.1.1 ⟶ ModuleFamily.module, f.1.2 c = some (0 : Fin 1)) ∧
      (¬ IsMarked w c →
        ∃ f : nerveEquiv w.1.1 ⟶ ModuleFamily.algebra, f.1.2 c = some (0 : Fin 1)) := by
  classical
  let Y : ModuleFamily.{u} := nerveEquiv w.1.1
  have hY : Function.Bijective Y.index := (vertex_mem_fullSubcomplex_iff _).1 w.1.2
  obtain ⟨i, rfl⟩ := hY.2 c
  let f : Y ⟶ ModuleFamily.colour Y i :=
    ⟨((ModuleFamily.keep Y i).1.1, fun c => if c = Y.index i then some (0 : Fin 1) else none),
      fun k => by
        change (if Y.index k = Y.index i then some (0 : Fin 1) else none) =
          (if k = i then some (0 : Fin 1) else none).map _
        simp only [hY.1.eq_iff]
        split_ifs <;> rfl⟩
  have hf : f.1.2 (Y.index i) = some (0 : Fin 1) := if_pos rfl
  have hi : IsMarked w (Y.index i) ↔ i ∈ Y.points.2 :=
    ⟨fun ⟨j, hj, h⟩ => hY.1 (Fin.ext h) ▸ hj, fun h => ⟨i, h, rfl⟩⟩
  have key : ∃ (g : Y ⟶ ModuleFamily.colour Y i) (c' : Fin (ModuleFamily.colour Y i).card),
    g.1.2 (Y.index i) = some c' := ⟨f, (0 : Fin 1), hf⟩
  have hmark : (∃ x, x ∈ (ModuleFamily.colour Y i).points.2) ↔ IsMarked w (Y.index i) :=
    ⟨fun ⟨_, h⟩ => hi.2 h, fun h => ⟨(0 : Fin 1), hi.1 h⟩⟩
  rcases ModuleFamily.colour_eq_or Y i with e | e <;> rw [e] at key hmark <;>
    obtain ⟨g, c', hg⟩ := key
  · exact ⟨fun _ => ⟨g, hg.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩,
      fun h => absurd (hmark.1 ⟨(0 : Fin 1), Set.mem_univ _⟩) h⟩
  · exact ⟨fun h => (hmark.2 h).choose_spec.elim,
      fun _ => ⟨g, hg.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩⟩

variable [Quasicategory O]

open Classical in
/-- An object that acts on `A` has at most the values of `A` at `X`, carried along. -/
theorem le_of_selfActions (hT : T ≫ JoinFam.proj L = altSlice.forget _ ≫ p)
    (hXT : ∀ m : ℕ, JoinFam.memOr (JoinFam.vertexFam (A.app _ X)) ⊥ m ≤
      JoinFam.memOr (JoinFam.vertexFam (T.app _ (identityArrow X))) ⊥ m)
    (v : (selfActions p (JoinFam.proj L) A X : SSet.{u}) _⦋0⦌) (w l)
    (c : Fin (baseSet pointedModules.proj w).card)
    (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card) :
    JoinFam.memOr (JoinFam.vertexFam (((homVertexEquiv _ _).symm v.1).app (op ⦋0⦌) (w, l))) ⊥
        (finProdFinEquiv (c, a)) ≤ if IsMarked w c then
          JoinFam.memOr (JoinFam.vertexFam (A.app _ ((altSlice.forget _).app _ l))) ⊥ a
        else JoinFam.memOr (JoinFam.vertexFam (T.app _ l)) ⊥ a := by
  have hF := JoinFam.symm_comp_proj (Q := selfActions p (JoinFam.proj L) A X)
    (inf_le_left.trans inf_le_left) v
  obtain ⟨hi, hc⟩ := (vertex_mem_fullSubcomplex_iff _).1 v.2.1.2
  let F := (homVertexEquiv _ _).symm v.1
  have hm (l) (a : Fin (baseSet (altSlice.forget _ ≫ p) l).card) :
      JoinFam.memOr (JoinFam.vertexFam (F.app (op ⦋0⦌) (pointedModules.module, l))) ⊥
        (finProdFinEquiv ((0 : Fin 1), a)) =
      JoinFam.memOr (JoinFam.vertexFam (A.app _ ((altSlice.forget _).app _ l))) ⊥ a := by
    have h := (congrArg (homVertexEquiv _ _).symm ((vertex_mem_fibre_iff _ _ _).1 v.2.2)).trans
      (Equiv.symm_apply_apply _ _)
    have h' := congrArg (fun f => f.app (op ⦋0⦌) l) ((homVertexEquiv_symm_pre_app
      (lift (SSet.const pointedModules.module) (𝟙 _)) v.1).symm.trans h)
    exact congrArg₂ (fun x => JoinFam.memOr (JoinFam.vertexFam x) ⊥) h' (by simp [finProdFinEquiv])
  by_cases h : IsMarked w c
  · obtain ⟨f, hf⟩ := (pointedModules.exists_toColour w c).1 h
    rw [if_pos h, ← hm]
    exact (memOr_along hF (w' := pointedModules.module) f l a).1 c (0 : Fin 1) hf
  obtain ⟨f, hf⟩ := (pointedModules.exists_toColour w c).2 h
  rw [if_neg h]
  refine ((memOr_along hF (w' := pointedModules.algebra) f l a).1 c (0 : Fin 1) hf).trans ?_
  have hid (l₀) (h : l₀ = identityArrow X) (a₀ : Fin (baseSet (altSlice.forget _ ≫ p) l₀).card) :
      JoinFam.memOr (JoinFam.vertexFam (F.app (op ⦋0⦌) (pointedModules.algebra, l₀))) ⊥
        (finProdFinEquiv ((0 : Fin 1), a₀)) ≤
          JoinFam.memOr (JoinFam.vertexFam (T.app _ l₀)) ⊥ a₀ := by
    subst h
    refine le_trans ?_ (hXT a₀)
    refine (memOr_along hF (w := pointedModules.pair) (w' := pointedModules.algebra)
      ModuleFamily.toAlgebra _ a₀).2 (fun e he => ?_) (0 : Fin 1) _ fun c _ => ?_
    · refine (hi e _ ((FieldTheoryResults.DefectTriple.isInertEdgeOver_moduleOperad_iff _).2
        (he ▸ ModuleFamily.isCoCartesianEdge_toAlgebra)) ?_).2
      rw [σ_naturality_apply]
      exact isInertEdgeOver_σ_zero p _
    · refine ((memOr_along hF (w := pointedModules.pair) (w' := pointedModules.module)
        (ModuleFamily.regroup ModuleFamily.actingPair (fun _ => (0 : Fin 1)) ≫ ModuleFamily.act)
          _ a₀).1 c (0 : Fin 1) rfl).trans (le_of_eq ((hm _ a₀).trans ?_))
      refine congrArg (fun x => JoinFam.memOr (JoinFam.vertexFam (A.app _ x)) ⊥ a₀) ?_
      exact SSet.yonedaEquiv_const X
  obtain ⟨t, ht₁, rfl⟩ : ∃ t, (altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).δ 1 t =
      identityArrow X ∧ (altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O)).δ 0 t = l := by
    obtain ⟨t⟩ := (show IsStronglyInitial (identityArrow X) from
      HomInitial.isStronglyInitial_identity X).nonempty_edge l
    exact ⟨t.edge, t.src_eq, t.tgt_eq⟩
  obtain ⟨D, D', ψ, hψ⟩ := ComposableArrows.mk₁_surjective
    ((altSlice.forget _ ≫ p).app _ t : ComposableArrows FinPtd.{u} 1)
  obtain rfl := (baseSet_δ t hψ).1
  obtain rfl := (baseSet_δ t hψ).2
  have hF' := (JoinFam.memOr_pair F hF ((pointedModules : SSet.{u}).σ 0 pointedModules.algebra)
    t _ ψ (app_σ_zero _ _) hψ).2.1 (hc pointedModules.algebra rfl t) (0 : Fin 1) a
  rw [show (pointedModules : SSet.{u}).δ 1
      ((pointedModules : SSet.{u}).σ 0 pointedModules.algebra) = pointedModules.algebra from
        δ_comp_σ_succ_apply (i := 0) _,
    show (pointedModules : SSet.{u}).δ 0
      ((pointedModules : SSet.{u}).σ 0 pointedModules.algebra) = pointedModules.algebra from
        δ_comp_σ_self_apply (i := 0) _] at hF'
  refine hF' _ fun c a₀ _ ha => ?_
  obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (hid _ ht₁ a₀).trans ((JoinFam.memOr_edge_iff T hT t ψ hψ).1 a₀ a ha)

omit [OrderBot L] [Quasicategory O] in
/-- Finality among the actions on `A` is decided on the values. -/
theorem mem_selfActions_of_forall {Δ : SimplexCategoryᵒᵖ}
    (x : ((ihom ((pointedModules.{u} : SSet.{u}) ⊗
      altSlice (SSet.const X : (Δ[0] : SSet.{u}) ⟶ O))).obj (nerve (JoinFam L))).obj Δ)
    (hx : x ∈ (fibre ((ihom _).map (JoinFam.proj L)) (homVertexEquiv _ NFin.{u}
      (smashProj pointedModules.proj (altSlice.forget _ ≫ p)))).obj Δ)
    (hv : ∀ v : ⦋0⦌ ⟶ Δ.unop, ((ihom _).obj (nerve (JoinFam L))).map v.op x ∈
      (selfActions p (JoinFam.proj L) A X).obj _) :
    x ∈ (selfActions p (JoinFam.proj L) A X).obj Δ :=
  ⟨⟨hx, fun v => (vertex_mem_fullSubcomplex_iff _).1 (hv v).1.2⟩,
    NerveOver.mem_fibre_pre_of_forall (JoinFam.index L) _ _ x hx fun v => (hv v).2⟩

omit [OrderBot L] [Quasicategory O] in
/-- The part of an action at the identity of `X`, at an object of `pointedModules`. -/
theorem app_identity (z : (selfActions p (JoinFam.proj L) A X : SSet.{u}) _⦋0⦌) (w) :
    (lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ _).symm z.1).app (op ⦋0⦌) w =
      ((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌) (w, identityArrow X) :=
  congrArg (fun l => ((homVertexEquiv _ _).symm z.1).app (op ⦋0⦌) (w, l))
    (show (SSet.const (identityArrow X) : (pointedModules.{u} : SSet.{u}) ⟶ _).app
      (op ⦋0⦌) w = identityArrow X from SSet.const_app_vertex _ w)

omit [OrderBot L] [Quasicategory O] in
/-- The part of an action at the identity of `X` lies over the smash product with `X`. -/
theorem identity_comp_proj (z : (selfActions p (JoinFam.proj L) A X : SSet.{u}) _⦋0⦌) :
    (lift (𝟙 _) (SSet.const (identityArrow X)) ≫ (homVertexEquiv _ _).symm z.1) ≫
      JoinFam.proj L = lift (𝟙 _) (SSet.const X) ≫ smashProj pointedModules.proj p := by
  have h : lift (𝟙 (pointedModules.{u} : SSet.{u})) (SSet.const (identityArrow X)) ≫
      (_ ◁ altSlice.forget _) = lift (𝟙 _) (SSet.const X) := by
    rw [lift_whiskerLeft, const_comp]
    exact congrArg (fun x => lift (𝟙 _) (SSet.const x)) (SSet.yonedaEquiv_const X)
  rw [Category.assoc, JoinFam.symm_comp_proj (Q := selfActions p (JoinFam.proj L) A X)
    (inf_le_left.trans inf_le_left) z, ← h, Category.assoc]
  rfl

omit [OrderBot L] [Quasicategory O] in
/-- The number of members of an action at a pair. -/
theorem card_valueAt (v : (selfActions p (JoinFam.proj L) A X : SSet.{u}) _⦋0⦌) (w l) :
    (JoinFam.valueAt v.1 (w, l)).card = (baseSet pointedModules.proj w).card *
      (baseSet (altSlice.forget _ ≫ p) l).card :=
  congrArg (fun g => ((g.app (op ⦋0⦌) (w, l) : ComposableArrows FinPtd.{u} 0).obj 0).card)
    (JoinFam.symm_comp_proj (Q := selfActions p (JoinFam.proj L) A X)
      (inf_le_left.trans inf_le_left) v)

omit [OrderBot L] [Quasicategory O] in
/-- The identity of `X` ends at `X`. -/
theorem baseSet_identityArrow :
    baseSet (altSlice.forget _ ≫ p) (identityArrow X) = baseSet p X :=
  congrArg (fun x => baseSet p x) (SSet.yonedaEquiv_const X)

/-- The greatest object that acts on `A` has the values of `A`. -/
theorem exists_isHomTerminal_selfActions (hA : IsOperadMap p (JoinFam.proj L) A) (X : O _⦋0⦌) :
    ∃ z : (selfActions p (JoinFam.proj L) A X : SSet.{u}) _⦋0⦌, IsHomTerminal _ z ∧
      ∀ w (c : Fin (baseSet pointedModules.proj w).card) (a : Fin (baseSet p X).card),
        JoinFam.memOr (JoinFam.valueAt z.1 (w, identityArrow X)) ⊥ (finProdFinEquiv (c, a)) =
          JoinFam.memOr (JoinFam.vertexFam (A.app _ X)) ⊥ a := by
  obtain ⟨T, hT, hTc, hTA, hXT⟩ := exists_carried hA.1 X
  obtain ⟨z, hz⟩ := exists_selfActions hA hT hTc hTA
  refine ⟨z, (JoinFam.isHomTerminal_iff_forall_le (inf_le_left.trans inf_le_left)
    (mem_selfActions_of_forall (A := A)) ⊥ z).2 fun v => ?_, fun w c => ?_⟩
  · rintro ⟨w, l⟩ m hm
    obtain ⟨⟨c, a⟩, hca⟩ := finProdFinEquiv.surjective ⟨m, lt_of_lt_of_eq hm (card_valueAt v w l)⟩
    obtain rfl : (finProdFinEquiv (c, a) : ℕ) = m := congrArg Fin.val hca
    exact (le_of_selfActions hT hXT v w l c a).trans (le_of_eq (hz w l c a).symm)
  · have hX : (altSlice.forget _).app _ (identityArrow X) = X := SSet.yonedaEquiv_const X
    rw [← baseSet_identityArrow (p := p) (X := X)]
    refine fun a => (hz w (identityArrow X) c a).trans ?_
    split_ifs
    · rw [hX]
    · exact le_antisymm ((hTA _ _).trans (le_of_eq (by rw [hX]))) (hXT a)

/-- **An algebra in a join-semilattice is the centralizer of its own identity.** -/
theorem isModuleCentralizer_iff (hA : IsOperadMap p (JoinFam.proj L) A) (X : O _⦋0⦌)
    {f : (pointedModules.{u} : SSet.{u}) ⟶ nerve (JoinFam L)}
    (hf : f ≫ JoinFam.proj L = lift (𝟙 _) (SSet.const X) ≫ smashProj pointedModules.proj p) :
    IsModuleCentralizer p (JoinFam.proj L) A X f ↔
      ∀ w (c : Fin (baseSet pointedModules.proj w).card) (a : Fin (baseSet p X).card),
      JoinFam.memOr (JoinFam.vertexFam (f.app _ w)) ⊥ (finProdFinEquiv (c, a)) =
        JoinFam.memOr (JoinFam.vertexFam (A.app _ X)) ⊥ a := by
  obtain ⟨z, hzt, hz⟩ := exists_isHomTerminal_selfActions hA X
  constructor
  · rintro ⟨-, -, z', rfl, hzt'⟩ w c a
    have hfin := JoinFam.isHomTerminal_iff_forall_le (Q := selfActions p (JoinFam.proj L) A X)
      (inf_le_left.trans inf_le_left) mem_selfActions_of_forall ⊥
    have hm : (finProdFinEquiv (c, a) : ℕ) < (baseSet pointedModules.proj w).card *
        (baseSet (altSlice.forget _ ≫ p) (identityArrow X)).card := by
      rw [baseSet_identityArrow]
      exact (finProdFinEquiv (c, a)).2
    rw [app_identity z' w]
    refine Eq.trans (le_antisymm ?_ ?_) (hz w c a)
    · exact (hfin z).1 hzt z' (w, identityArrow X) _ (lt_of_lt_of_eq hm (card_valueAt z' _ _).symm)
    · exact (hfin z').1 hzt' z (w, identityArrow X) _ (lt_of_lt_of_eq hm (card_valueAt z _ _).symm)
  · intro hv
    refine ⟨inferInstance, hA, z,
      JoinFam.hom_ext ((identity_comp_proj z).trans hf.symm) fun w => ?_, hzt⟩
    rw [app_identity z w]
    refine ComposableArrows.ext₀ (JoinFam.ext_memOr
      ((card_valueAt z w _).trans (by rw [baseSet_identityArrow])) ?_ ⊥ fun j => ?_)
    · refine (congrArg (fun g => ((g.app (op ⦋0⦌) w : ComposableArrows FinPtd.{u} 0).obj 0).card)
        hf).trans ?_
      exact congrArg (fun x => (baseSet pointedModules.proj w).card * (baseSet p x).card)
        (SSet.const_app_vertex X w)
    · obtain ⟨⟨c, a⟩, rfl⟩ := finProdFinEquiv.surjective j
      exact (hz w c a).trans (hv w c a).symm

end Endomorphisms

end ChainFactorization
