/-
Local quasi-isomorphisms give quasi-isomorphisms of the Čech complexes.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Exactness

/-!
# Maps of complexes with local conditions

A map of complexes with local conditions gives a map of their Čech complexes.  If its cone is exact
at each point, it induces isomorphisms of the cohomology of the graded pieces of the Čech complexes.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.Hom F G`: the maps.
* `FurtherNotions.DeligneWeight.LocalComplex.Hom.cone`: the cone of a map.
* `FurtherNotions.DeligneWeight.LocalComplex.Hom.IsLocalQuasiIso`: the cone is exact at each point.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.IsLocalQuasiIso.exists_cech`: such a map is a filtered
  quasi-isomorphism of the Čech complexes.
-/

open Topology Set

noncomputable section

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v v'

/-- A **map of complexes with local conditions**. -/
structure Hom {X : Type u} (F : LocalComplex.{u, v} X) (G : LocalComplex.{u, v'} X) where
  /-- The map of the elements. -/
  f : F.A →+ G.A
  f_d : ∀ a, f (F.d a) = G.d (f a)
  f_mem : ∀ {V n m a}, a ∈ F.P V n m → f a ∈ G.P V n m

namespace Hom

variable {X : Type u} {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X} (φ : F.Hom G)

/-- The **cone** of a map of complexes with local conditions. -/
def cone : LocalComplex X where
  A := F.A × G.A
  d :=
    { toFun a := (-F.d a.1, φ.f a.1 + G.d a.2)
      map_zero' := by simp
      map_add' a b := Prod.ext (by simp [add_comm]) (by simp [add_add_add_comm]) }
  P V n m := (F.P V (n + 1) m).prod (G.P V n m)
  d_d a := Prod.ext (by simp [F.d_d]) (by simp [φ.f_d, G.d_d])
  anti h _ _ _ ha := ⟨F.anti h ha.1, G.anti h ha.2⟩
  mono h _ ha := ⟨F.mono h ha.1, G.mono h ha.2⟩
  d_mem ha := ⟨AddSubgroup.neg_mem _ (F.d_mem ha.1),
    AddSubgroup.add_mem _ (φ.f_mem ha.1) (G.d_mem ha.2)⟩
  mem_empty ha m' := ⟨F.mem_empty ha.1 m', G.mem_empty ha.2 m'⟩

/-- The map of the Čech complexes. -/
def cech : F.Cech →+ G.Cech where
  toFun w b x := φ.f (w b x)
  map_zero' := by
    funext b x
    simp
  map_add' v w := by
    funext b x
    simp

theorem cech_apply (w : F.Cech) (b : ℕ) (x : Fin (b + 1) → X) : φ.cech w b x = φ.f (w b x) := rfl

theorem cech_cechFace (w : F.Cech) : φ.cech (F.cechFace w) = G.cechFace (φ.cech w) := by
  funext b x
  cases b with
  | zero => exact map_zero φ.f
  | succ b => simp only [cech_apply, cechFace_succ, map_sum, map_zsmul]

theorem cech_cechD (w : F.Cech) : φ.cech (F.cechD w) = G.cechD (φ.cech w) := by
  funext b x
  rw [cechD_apply, ← cech_cechFace, cech_apply, cech_apply, cech_apply, cechD_apply, map_add,
    map_zsmul, φ.f_d]

theorem cech_mem [TopologicalSpace X] {n m : ℤ} {w : F.Cech} (hw : w ∈ F.cechStep n m) :
    φ.cech w ∈ G.cechStep n m :=
  let ⟨N, hN, h⟩ := hw
  ⟨N, hN, fun b x => φ.f_mem (h b x)⟩

/-- A map is a **local quasi-isomorphism** in the step `m` of the filtration modulo the step before
if its cone is exact at each point. -/
def IsLocalQuasiIso [TopologicalSpace X] (m : ℤ) : Prop := φ.cone.IsPointwiseExact m

/-- The pair of two Čech cochains, as one of the cone. -/
def pair (w : F.Cech) (v : G.Cech) : φ.cone.Cech := fun b x => ((-1 : ℤ) ^ b • w b x, v b x)

theorem cechD_pair (w : F.Cech) (v : G.Cech) :
    φ.cone.cechD (φ.pair w v) = φ.pair (-F.cechD w) (φ.cech w + G.cechD v) := by
  have hface (b : ℕ) (x : Fin (b + 1) → X) : φ.cone.cechFace (φ.pair w v) b x =
      (-((-1 : ℤ) ^ b • F.cechFace w b x), G.cechFace v b x) := by
    cases b with
    | zero =>
      refine Prod.ext ?_ rfl
      change (0 : F.A) = _
      simp
    | succ b =>
      change ∑ j : Fin (b + 2), (-1 : ℤ) ^ (j : ℕ) • (((-1 : ℤ) ^ b • w b (x ∘ j.succAbove),
        v b (x ∘ j.succAbove)) : F.A × G.A) = _
      refine Prod.ext ?_ ?_
      · simp [cechFace_succ, Prod.fst_sum, Finset.smul_sum, pow_succ, smul_comm ((-1 : ℤ) ^ b)]
      · simp [cechFace_succ, Prod.snd_sum]
  funext b x
  rw [cechD_apply, hface]
  change (-1 : ℤ) ^ b • ((-F.d ((-1 : ℤ) ^ b • w b x), φ.f ((-1 : ℤ) ^ b • w b x) + G.d (v b x)) :
    F.A × G.A) + _ = _
  refine Prod.ext ?_ ?_
  · simp [pair, cechD_apply, add_comm]
  · simp [pair, cechD_apply, cech_apply, smul_smul, ← mul_pow, add_assoc]

end Hom

namespace Hom

variable {X : Type u} [TopologicalSpace X] {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X}
  {φ : F.Hom G} {n m : ℤ} {w : F.Cech} {v : G.Cech}

theorem pair_mem (hw : w ∈ F.cechStep (n + 1) m) (hv : v ∈ G.cechStep n m) :
    φ.pair w v ∈ φ.cone.cechStep n m := by
  obtain ⟨N, hN, hw⟩ := hw
  obtain ⟨N', hN', hv⟩ := hv
  refine ⟨fun x => N x ∩ N' x, fun x => Filter.inter_mem (hN x) (hN' x), fun b x => ⟨?_, ?_⟩⟩
  · rw [show n - (b : ℤ) + 1 = n + 1 - b by ring]
    exact zsmul_mem (F.anti (iInter_mono fun _ => inter_subset_left) (hw b x)) _
  · exact G.anti (iInter_mono fun _ => inter_subset_right) (hv b x)

theorem exists_pair {u : φ.cone.Cech} (hu : u ∈ φ.cone.cechStep n m) :
    ∃ w ∈ F.cechStep (n + 1) m, ∃ v ∈ G.cechStep n m, φ.pair w v = u := by
  obtain ⟨N, hN, hu⟩ := hu
  refine ⟨fun b x => (-1 : ℤ) ^ b • (u b x).1, ⟨N, hN, fun b x => ?_⟩, fun b x => (u b x).2,
    ⟨N, hN, fun b x => (hu b x).2⟩, funext fun b => funext fun x => Prod.ext ?_ rfl⟩
  · rw [show n + 1 - (b : ℤ) = n - b + 1 by ring]
    exact AddSubgroup.zsmul_mem _ (hu b x).1 _
  · change (-1 : ℤ) ^ b • (-1 : ℤ) ^ b • (u b x).1 = (u b x).1
    rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

theorem mem_of_pair_mem (h : φ.pair w v ∈ φ.cone.cechStep n m) :
    w ∈ F.cechStep (n + 1) m ∧ v ∈ G.cechStep n m := by
  obtain ⟨w', hw', v', hv', h'⟩ := exists_pair h
  have h1 (b : ℕ) (x : Fin (b + 1) → X) := congrFun (congrFun h' b) x
  have hw : w' = w := funext fun b => funext fun x => by
    have h2 : (-1 : ℤ) ^ b • w' b x = (-1 : ℤ) ^ b • w b x := congrArg Prod.fst (h1 b x)
    have h3 := congrArg ((-1 : ℤ) ^ b • ·) h2
    simpa only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] using h3
  have hv : v' = v := funext fun b => funext fun x => congrArg Prod.snd (h1 b x)
  exact ⟨hw ▸ hw', hv ▸ hv'⟩

end Hom

namespace Hom

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X} {φ : F.Hom G} {n m k : ℤ} {w : F.Cech}
  {v : G.Cech}

/-- **The Čech principle.**  A local quasi-isomorphism of complexes that are bounded below is a
quasi-isomorphism of the graded pieces of the Čech complexes: each cocycle of the cone of the map of
the Čech complexes, in the step `m` modulo the step before, is a coboundary. -/
theorem IsLocalQuasiIso.exists_cech (h : φ.IsLocalQuasiIso m)
    (hF : ∀ V n, n < k → ∀ a ∈ F.P V n m, a ∈ F.P V n (m - 1))
    (hG : ∀ V n, n < k → ∀ a ∈ G.P V n m, a ∈ G.P V n (m - 1)) (hw : w ∈ F.cechStep (n + 1) m)
    (hv : v ∈ G.cechStep n m) (hdw : F.cechD w ∈ F.cechStep (n + 2) (m - 1))
    (hdv : φ.cech w + G.cechD v ∈ G.cechStep (n + 1) (m - 1)) :
    ∃ w' ∈ F.cechStep n m, ∃ v' ∈ G.cechStep (n - 1) m,
      w + F.cechD w' ∈ F.cechStep (n + 1) (m - 1) ∧
        v - (φ.cech w' + G.cechD v') ∈ G.cechStep n (m - 1) := by
  obtain ⟨u, hu, hwu⟩ := h.exists_cechD (k := k - 1) (n := n) (w := φ.pair w v)
    (fun V n hn a ha => ⟨hF V _ (by omega) _ ha.1, hG V _ (by omega) _ ha.2⟩) (pair_mem hw hv) (by
      rw [cechD_pair]
      exact pair_mem (neg_mem (by rwa [show n + 1 + 1 = n + 2 by ring])) hdv)
  obtain ⟨w', hw', v', hv', rfl⟩ := exists_pair hu
  rw [sub_add_cancel] at hw'
  have h1 : φ.pair w v - φ.cone.cechD (φ.pair w' v') =
      φ.pair (w + F.cechD w') (v - (φ.cech w' + G.cechD v')) := by
    rw [cechD_pair]
    funext b x
    refine Prod.ext ?_ rfl
    change (-1 : ℤ) ^ b • w b x - (-1 : ℤ) ^ b • -F.cechD w' b x =
      (-1 : ℤ) ^ b • (w b x + F.cechD w' b x)
    rw [smul_neg, sub_neg_eq_add, smul_add]
  obtain ⟨h2, h3⟩ := mem_of_pair_mem (h1 ▸ hwu)
  exact ⟨w', hw', v', hv', h2, h3⟩

end Hom

end FurtherNotions.DeligneWeight.LocalComplex

end
