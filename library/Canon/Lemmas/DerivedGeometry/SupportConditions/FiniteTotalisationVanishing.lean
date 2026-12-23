import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteTotalisationColimit

/-!
# Families of totalisations with nothing in the limit

If some stage of every tower of a filtered family restricts trivially to the one before and
every cocycle of positive degree becomes a coboundary at a later index, every cocycle of degree
zero becomes zero at a later index. The maps of stages need not compose: only those of the
cochains in degree zero must.

## Main results

* `DerivedGeometry.SupportConditions.TotalisationTower.exists_onC_eq_zero`
* `DerivedGeometry.SupportConditions.TotalisationTower.IsExactAbove.r_eq_zero_of_limit`
-/

universe v w u

open CategoryTheory

namespace DerivedGeometry.SupportConditions.TotalisationTower

/-- Above a stage from which on the cochains are exact, a limit without elements makes the
restriction zero. -/
theorem IsExactAbove.r_eq_zero_of_limit {X : TotalisationTower.{u}} {N : ℕ}
    (h : X.IsExactAbove N) (L : Limit X) {i : ℤ} (hL : ∀ g : L.G i, g = 0) : X.r N i = 0 := by
  ext y
  obtain ⟨g, hg⟩ := (L.range_π_eq h i).ge ⟨y, rfl⟩
  rw [← hg, hL g, map_zero, AddMonoidHom.zero_apply]

/-- The composite restriction to the first stage. -/
def restrictZero (X : TotalisationTower.{u}) (i : ℤ) : ∀ s, X.T s i →+ X.T 0 i
  | 0 => .id _
  | s + 1 => (restrictZero X i s).comp (X.r s i)

/-- The composite restriction is natural. -/
theorem Hom.restrictZero_onT {X Y : TotalisationTower.{u}} (f : Hom X Y) (i : ℤ) :
    ∀ s x, restrictZero Y i s (f.onT s i x) = f.onT 0 i (restrictZero X i s x)
  | 0, _ => rfl
  | s + 1, x => (congrArg (restrictZero Y i s) (f.r_onT s i x)).trans
      (f.restrictZero_onT i s _)

/-- **Cocycles of degree zero die in a filtered family with nothing in the limit.** -/
theorem exists_onC_eq_zero {K : Type w} [Category.{v} K] (X : K → TotalisationTower.{u})
    (φ : ∀ {k l : K}, (k ⟶ l) → Hom (X k) (X l)) (i : ℤ)
    (hid : ∀ k c, (φ (𝟙 k)).onC 0 i c = c)
    (hcomp : ∀ {k l m : K} (f : k ⟶ l) (g : l ⟶ m) c,
      (φ (f ≫ g)).onC 0 i c = (φ g).onC 0 i ((φ f).onC 0 i c))
    {N : ℕ} (hr : ∀ k, (X k).r N i = 0)
    (hex : ∀ k s (c : (X k).C (s + 1) (i + 1)), (X k).d (s + 1) (i + 1) c = 0 →
      ∃ (l : K) (f : k ⟶ l) (c' : (X l).C s i), (φ f).onC (s + 1) (i + 1) c = (X l).d s i c')
    {k : K} {y : (X k).C 0 i} (hy : (X k).d 0 i y = 0) :
    ∃ (l : K) (f : k ⟶ l), (φ f).onC 0 i y = 0 := by
  -- lifts to the stages, killed by the connecting maps
  have key : ∀ s, ∃ (l : K) (f : k ⟶ l) (t : (X l).T s i), (X l).δ s i t = 0 ∧
      restrictZero (X l) i s t = (X l).a 0 i ((φ f).onC 0 i y) := fun s => by
    induction s with
    | zero => exact ⟨k, 𝟙 k, (X k).a 0 i y, hy, by rw [hid]; rfl⟩
    | succ s ih =>
      obtain ⟨l, f, t, ht, hty⟩ := ih
      obtain ⟨t', rfl⟩ := ((X l).exact_r_δ s i t).1 ht
      obtain ⟨m, g, c', hc'⟩ := hex l (s + 1) ((X l).δ (s + 1) i t') (by
        rw [d_apply, ((X l).exact_δ_a (s + 1) i).apply_apply_eq_zero, map_zero])
      refine ⟨m, f ≫ g, (φ g).onT (s + 1) i t' - (X m).a (s + 1) i c', ?_, ?_⟩
      · rw [map_sub, (φ g).δ_onT, hc', d_apply, sub_self]
      · rw [map_sub, (φ g).restrictZero_onT]
        change (φ g).onT 0 i (restrictZero (X l) i s ((X l).r s i t')) -
          restrictZero (X m) i s ((X m).r s i ((X m).a (s + 1) i c')) = _
        rw [((X m).exact_a_r s i).apply_apply_eq_zero, map_zero, sub_zero, hty, hcomp,
          (φ g).a_onC]
  obtain ⟨l, f, t, -, ht⟩ := key (N + 1)
  refine ⟨l, f, ((X l).bijective_a_zero i).1 ?_⟩
  rw [← ht, map_zero]
  change restrictZero (X l) i N ((X l).r N i t) = 0
  rw [hr l, AddMonoidHom.zero_apply, map_zero]

end DerivedGeometry.SupportConditions.TotalisationTower
