import Canon.ChainFactorization.DefectTriple.Proofs.Additivity.TimedCell
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Extension

/-!
# Maps out of the collage agreeing on partial grids

Two maps out of the collage over the pointed sets which agree on partial grids and send inert
arrows out of partial grids to coCartesian edges are the ends of a map out of the collage times
the interval over the pointed sets.

## Main results

* `Canon.PartialGrid.exists_timedMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst snd)

universe u

namespace Canon.PartialGrid

open RelativeExtension RelativeJoin

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}} {k : ℕ}
  {Φs : Fin 2 → (upCollage.{u} n ⟶ valueSpace S)}

/-- A property of the simplices of a stage holds if it holds at the shorter ones, at the
simplices starting at discs and at their joins with grids. -/
theorem short_succ_induction {Q : ∀ {m : SimplexCategoryᵒᵖ}, (timedCollage.{u} n).obj m → Prop}
    (hshort : ∀ {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m),
      Short (IsTimedGrid.{u} n) k σ → Q σ)
    (htop : ∀ ρ : (timedCollage.{u} n) _⦋k⦌,
      ¬ IsTimedGrid.{u} n (RelativeExtension.firstVertex ρ) → Q (m := op ⦋k⦌) ρ)
    (hjoin : ∀ (ρ : (timedCollage.{u} n) _⦋k⦌),
      ¬ IsTimedGrid.{u} n (RelativeExtension.firstVertex ρ) → ∀ {a : SimplexCategory}
        (κ : (overSimplex (IsTimedGrid.{u} n) ρ : SSet.{u}).obj (op a)),
          Q (m := op (joinObj k a)) κ.1)
    {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m)
    (hσ : Short (IsTimedGrid.{u} n) (k + 1) σ) : Q σ := by
  by_cases h : Short (IsTimedGrid.{u} n) k σ
  · exact hshort σ h
  obtain ⟨i, hi, hPi⟩ : ∃ i : Fin (m.unop.len + 1), (i : ℕ) + k ≤ m.unop.len ∧
      ¬ IsTimedGrid.{u} n
        ((timedCollage.{u} n).map (SimplexCategory.const ⦋0⦌ m.unop i).op σ) := by
    simp only [Short, not_forall] at h
    obtain ⟨i, hi, hP⟩ := h
    exact ⟨i, hi, hP⟩
  have hlen : (i : ℕ) + k = m.unop.len := by
    by_contra hne
    exact hPi (hσ i (by omega))
  obtain ⟨m⟩ := m
  induction m using SimplexCategory.rec with | _ N => ?_
  change (i : ℕ) + k = N at hlen
  obtain ⟨_ | a, hiN⟩ := i
  · obtain rfl : k = N := by simpa using hlen
    exact htop σ hPi
  · obtain rfl : N = a + k + 1 := by
      change a + 1 + k = N at hlen
      omega
    let ρ : (timedCollage.{u} n) _⦋k⦌ := (timedCollage.{u} n).map (rightIncl k ⦋a⦌).op σ
    have hρ : ¬ IsTimedGrid.{u} n (RelativeExtension.firstVertex ρ) := fun hP ↦
      hPi ((isTimedGrid_map_iff (rightIncl k ⦋a⦌) σ (0 : Fin (k + 1))).1 hP)
    exact hjoin ρ hρ (a := ⦋a⦌) ⟨σ, rfl, fun l ↦ hσ (left (m := a) (n := k) l)
      (show (l : ℕ) + (k + 1) ≤ a + k + 1 by
        have := l.isLt
        change (l : ℕ) < a + 1 at this
        omega)⟩

/-- The first stage takes the common values at partial grids. -/
theorem exists_timedStage_zero
    (hgrids : SSet.uliftFunctor.{u, 0}.map (gridsIncl n) ≫ Φs 0 =
      SSet.uliftFunctor.{u, 0}.map (gridsIncl n) ≫ Φs 1)
    (hends : ∀ t, Φs t ≫ RelativeNerve.reversedBase S.diagram =
      SSet.uliftFunctor.{u, 0}.map (collageBase n)) :
    ∃ Φ : TimedStage n S 0, IsTimedStage Φs Φ := by
  let Φ : TimedStage n S 0 :=
    { val := fun _ {m} x _ ↦ (Φs 0).app m (under x).1
      val_map := fun {_ m m'} f x _ _ ↦ NatTrans.naturality_apply (Φs 0) f (under x).1
      val_push := fun _ _ _ _ ↦ rfl }
  refine ⟨Φ, fun {t m} σ h _ ↦ ?_, fun {m} σ _ ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (hends 0) m) σ.1⟩
  obtain ⟨τ, hτ⟩ := exists_gridsIncl σ.1.down fun j ↦ h j (Nat.le_of_lt_succ j.isLt)
  show (Φs 0).app m σ.1 = (Φs t).app m σ.1
  obtain rfl | rfl : t = 0 ∨ t = 1 := Fin.exists_fin_two.1 ⟨t, rfl⟩
  · rfl
  · rw [show σ.1 = (SSet.uliftFunctor.{u, 0}.map (gridsIncl n)).app m ⟨τ⟩ from
      ULift.ext _ _ hτ.symm]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hgrids m) ⟨τ⟩

/-- A vertex sits at one time. -/
theorem exists_atTime_vertex (v : (timedCollage.{u} n) _⦋0⦌) :
    ∃ t, AtTime (m := op ⦋0⦌) t v :=
  ⟨timeAt (m := op ⦋0⦌) v (0 : Fin 1), fun l _ ↦
    congrArg (timeAt (m := op ⦋0⦌) v) (Subsingleton.elim (α := Fin 1) l 0)⟩

/-- An edge starting at a grid has its discs at one time. -/
theorem exists_atTime_edge (e : (timedCollage.{u} n) _⦋1⦌)
    (h : IsTimedGrid.{u} n ((timedCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)) :
    ∃ t, AtTime (m := op ⦋1⦌) t e :=
  ⟨timeAt (m := op ⦋1⦌) e (1 : Fin 2), fun l hl ↦ by
    obtain rfl | rfl : l = 0 ∨ l = 1 := Fin.exists_fin_two.1 ⟨l, rfl⟩
    · exact absurd h hl
    · rfl⟩

/-- A stage over the interval lies over the pointed sets if it does at vertices and edges. -/
theorem timedBase_of_vertices_edges (Φ : TimedStage n S (k + 1))
    (h₀ : ∀ (v : (timedCollage.{u} n) _⦋0⦌)
      (h : Short (IsTimedGrid.{u} n) (k + 1) (m := op ⦋0⦌) v),
      (RelativeNerve.reversedBase S.diagram).app _ (Φ.valAt v h) =
        ⟨(collageBase n).app (op ⦋0⦌) v.1.down⟩)
    (h₁ : ∀ (e : (timedCollage.{u} n) _⦋1⦌)
      (h : Short (IsTimedGrid.{u} n) (k + 1) (m := op ⦋1⦌) e),
      (RelativeNerve.reversedBase S.diagram).app _ (Φ.valAt e h) =
        ⟨(collageBase n).app (op ⦋1⦌) e.1.down⟩)
    {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m)
    (h : Short (IsTimedGrid.{u} n) (k + 1) σ) :
    (RelativeNerve.reversedBase S.diagram).app m (Φ.valAt σ h) =
      ⟨(collageBase n).app m σ.1.down⟩ := by
  obtain ⟨⟨_ | l⟩⟩ := m
  · exact h₀ σ h
  refine ULift.ext _ _ ((Nerve.strictSegal SegalGammaᵒᵖ).spineInjective
    (SSet.Path.ext' fun i ↦ ?_))
  let g : (⦋1⦌ : SimplexCategory) ⟶ ⦋l + 1⦌ := SimplexCategory.mkOfSucc i
  have hs : Short (IsTimedGrid.{u} n) (k + 1) ((timedCollage.{u} n).map g.op σ) := fun j hj ↦ by
    change (j : ℕ) + (k + 1) ≤ 1 at hj
    obtain rfl : k = 0 := by omega
    obtain rfl : j = 0 := Fin.ext (show (j : ℕ) = 0 by omega)
    refine (congrArg (IsTimedGrid.{u} n)
      (map_vertexMap (X := timedCollage.{u} n) g σ 0)).mpr (h i.castSucc ?_)
    show (i : ℕ) + 1 ≤ l + 1
    omega
  have e := h₁ _ hs
  rw [Φ.valAt_map g.op σ h hs, NatTrans.naturality_apply] at e
  exact (congrArg ULift.down e).trans (NatTrans.naturality_apply (collageBase n) g.op σ.1.down)

variable (hn : 1 ≤ n)
  (hlegs : ∀ e : (upCollage.{u} n) _⦋1⦌,
    IsUpGrid.{u} n ((upCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e) →
    SegalGamma.IsInert
      ((collageBase n).app _ e.down : ComposableArrows SegalGammaᵒᵖ 1).hom.unop →
    RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv ((Φs 0).app (op ⦋1⦌) e)))
  (hends : ∀ t, Φs t ≫ RelativeNerve.reversedBase S.diagram =
    SSet.uliftFunctor.{u, 0}.map (collageBase n))

include hn hlegs hends in
/-- A stage over the interval extends to the next. -/
theorem exists_timedStage_succ {Φ : TimedStage n S k} (hΦ : IsTimedStage Φs Φ) :
    ∃ Φ' : TimedStage n S (k + 1), IsTimedStage Φs Φ' ∧ ∀ {c : Discrete PUnit.{1}}
      {m : SimplexCategoryᵒᵖ} (x : (over (timedPoint.{u} n) c : SSet.{u}).obj m)
      (h : Short (IsTimedGrid.{u} n) k (under x)),
        Φ'.val c x (h.mono (Nat.le_succ k)) = Φ.val c x h := by
  choose C hCbase hCkeep using fun (ρ : (timedCollage.{u} n) _⦋k⦌)
    (hρ : ¬ IsTimedGrid.{u} n (RelativeExtension.firstVertex ρ)) ↦
      exists_timedCell ρ hn hΦ hlegs hends hρ
  obtain ⟨Φ', h₀, hfill, hapex⟩ := exists_extend C
  have hkeep : ∀ {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m)
      (h : Short (IsTimedGrid.{u} n) k σ),
      TimedStage.valAt Φ' σ (h.mono (Nat.le_succ _)) = Φ.valAt σ h :=
    fun σ h ↦ h₀ (overTimed σ) h
  have hvalTop : ∀ ρ hρ, TimedStage.valAt Φ' ρ (short_top ρ) = (C ρ hρ).apex := fun ρ hρ ↦
    (TimedStage.val_eq_valAt Φ' (topEl (timedPoint n) ρ) _).symm.trans (hapex ρ hρ)
  have keep : ∀ {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m)
      (hσ : Short (IsTimedGrid.{u} n) (k + 1) σ) {t : Fin 2}, AtTime t σ →
      TimedStage.valAt Φ' σ hσ = (Φs t).app m σ.1 := fun {m} σ hσ ↦
    short_succ_induction (Q := fun {m} σ ↦ ∀ (hσ : Short (IsTimedGrid.{u} n) (k + 1) σ)
        {t : Fin 2}, AtTime t σ → TimedStage.valAt Φ' σ hσ = (Φs t).app m σ.1)
      (fun σ h _ _ ht ↦ (hkeep σ h).trans (hΦ.keep σ h ht))
      (fun ρ hρ _ _ ht ↦ (hvalTop ρ hρ).trans (hCkeep ρ hρ ht).1)
      (fun ρ hρ {a} κ _ t ht ↦ ((TimedStage.val_eq_valAt Φ'
          (joinEl (timedPoint n) (IsTimedGrid n) ρ κ) _).symm.trans (hfill ρ hρ κ)).trans
        ((hCkeep ρ hρ (by
          refine fun l hl ↦ ?_
          have e : (timedCollage.{u} n).map (rightIncl k a).op κ.1 = ρ := κ.2.1
          exact (congrArg (fun w ↦ timeAt (m := op ⦋k⦌) w l) e).symm.trans
            (ht ((rightIncl k a).toOrderHom l) fun hg ↦
              hl (e ▸ (isTimedGrid_map_iff (rightIncl k a) κ.1 l).2 hg)))).2 κ))
      σ hσ hσ
  refine ⟨Φ', ⟨fun {t m} σ h ht ↦ keep σ h ht, ?_⟩, h₀⟩
  refine timedBase_of_vertices_edges Φ' (fun v h ↦ ?_) fun e h ↦ ?_
  · obtain ⟨t, ht⟩ := exists_atTime_vertex v
    exact (congrArg _ (keep v h ht)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (hends t) (op ⦋0⦌)) v.1)
  · by_cases h' : Short (IsTimedGrid.{u} n) k (m := op ⦋1⦌) e
    · exact (congrArg _ (hkeep e h')).trans (hΦ.base e h')
    by_cases he : IsTimedGrid.{u} n
        ((timedCollage.{u} n).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e)
    · obtain ⟨t, ht⟩ := exists_atTime_edge e he
      exact (congrArg _ (keep e h ht)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hends t) (op ⦋1⦌)) e.1)
    obtain rfl : k = 1 := by
      have h1 : ¬ k = 0 := by
        rintro rfl
        exact he (h 0 le_rfl)
      have h2 : ¬ 2 ≤ k := fun hk ↦ h' fun i hi ↦ by
        change (i : ℕ) + k ≤ 1 at hi
        omega
      omega
    exact (congrArg _ (hvalTop e he)).trans (hCbase e he)

include hn hlegs hends in
/-- **Maps out of the collage agreeing on partial grids are the ends of a map out of its product
with the interval.** -/
theorem exists_timedMap
    (hgrids : SSet.uliftFunctor.{u, 0}.map (gridsIncl n) ≫ Φs 0 =
      SSet.uliftFunctor.{u, 0}.map (gridsIncl n) ≫ Φs 1) :
    ∃ H : timedCollage.{u} n ⟶ valueSpace S,
      H ≫ RelativeNerve.reversedBase S.diagram =
          fst _ _ ≫ SSet.uliftFunctor.{u, 0}.map (collageBase n) ∧
        ∀ {t : Fin 2} {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m),
          AtTime t σ → H.app m σ = (Φs t).app m σ.1 := by
  obtain ⟨Φ₀, hΦ₀⟩ := exists_timedStage_zero hgrids hends
  let St := fun k ↦ {Φ : TimedStage n S k // IsTimedStage Φs Φ}
  have hnext : ∀ k (s : St k), ∃ s' : St (k + 1), ∀ {c : Discrete PUnit.{1}}
      {m : SimplexCategoryᵒᵖ} (x : (over (timedPoint.{u} n) c : SSet.{u}).obj m)
      (h : Short (IsTimedGrid.{u} n) k (under x)),
        s'.1.val c x (h.mono (Nat.le_succ k)) = s.1.val c x h := fun k s ↦
    (exists_timedStage_succ hn hlegs hends s.2).elim fun Φ h ↦ ⟨⟨Φ, h.1⟩, h.2⟩
  choose next hnext using hnext
  let s : ∀ k, St k := Nat.rec ⟨Φ₀, hΦ₀⟩ fun k ih ↦ next k ih
  obtain ⟨Φ, hΦ⟩ := exists_union (fun k ↦ (s k).1) fun k ↦ hnext k (s k)
  have hbig : ∀ {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m),
      Short (IsTimedGrid.{u} n) (m.unop.len + 1) σ := fun {m} σ i hi ↦ by omega
  have hval : ∀ {m : SimplexCategoryᵒᵖ} (σ : (timedCollage.{u} n).obj m) k
      (h : Short (IsTimedGrid.{u} n) k σ),
      Φ.val ⟨PUnit.unit⟩ (overTimed σ) trivial = (s k).1.valAt σ h :=
    fun σ k h ↦ hΦ k (overTimed σ) h
  refine ⟨{ app := fun m ↦ ↾fun σ ↦ Φ.val ⟨PUnit.unit⟩ (overTimed σ) trivial
            naturality := fun m m' g ↦ ?_ }, ?_, fun {t m} σ ht ↦ ?_⟩
  · ext σ
    exact (Φ.val_congr (eq_overTimed _).symm trivial trivial).trans
      (Φ.val_map g (overTimed σ) trivial trivial)
  · ext m σ
    exact (congrArg _ (hval σ _ (hbig σ))).trans ((s _).2.base σ (hbig σ))
  · exact (hval σ _ (hbig σ)).trans ((s _).2.keep σ (hbig σ) ht)

end Canon.PartialGrid
