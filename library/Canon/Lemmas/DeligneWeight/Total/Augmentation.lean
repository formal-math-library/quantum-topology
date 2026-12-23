/-
Augmentations of semi-cosimplicial complexes.
-/
import Canon.Lemmas.DeligneWeight.Total.MapFunctor

/-!
# Augmentations

A map to the level `0` of a semi-cosimplicial complex whose composites with the two face maps agree
gives a map to the total complex.  A semi-simplicial map over a continuous map gives such maps of
the complexes of a functor.

## Main definitions

* `FurtherNotions.DeligneWeight.FilteredLevels.augment ε h`: the map to the total complex.
* `FurtherNotions.DeligneWeight.MapFunctor.augment F hπ`: the case of a functor.
* `FurtherNotions.DeligneWeight.MapFunctor.HasWeight F hπ n m z`: the class of `z` has weight at most
  `m`.

## Main results

* `FurtherNotions.DeligneWeight.FilteredComplex.Hom.IsQuasiIso.exists_mem_coboundaries_iff`: a
  quasi-isomorphism respects the weights of the classes of cocycles.
* `FurtherNotions.DeligneWeight.MapFunctor.hasWeight_app_iff`: so do local quasi-isomorphisms.
-/

open CategoryTheory

namespace FurtherNotions.DeligneWeight

universe u v w

/-- A quasi-isomorphism respects the **weights of the classes of cocycles**. -/
theorem FilteredComplex.Hom.IsQuasiIso.exists_mem_coboundaries_iff {K : FilteredComplex.{u}}
    {L : FilteredComplex.{v}} {f : Hom K L} (hf : f.IsQuasiIso) {n l m : ℤ} {x : K}
    (hx : x ∈ K.weight n l) (hdx : K.d x = 0) :
    (∃ m', f x ∈ L.coboundaries n m' m) ↔ ∃ m', x ∈ K.coboundaries n m' m := by
  refine ⟨fun ⟨m', h⟩ => ⟨max m (max l m'), (hf.bijectiveBetween (le_max_left _ _)).mem_coboundaries
    n x ⟨weight_le (by omega) hx, by simp [hdx, zero_mem]⟩ ?_⟩,
      fun ⟨m', h⟩ => ⟨m', f.map_mem_coboundaries h⟩⟩
  obtain ⟨y, hy, h⟩ := FilteredComplex.mem_coboundaries.1 h
  exact FilteredComplex.mem_coboundaries.2 ⟨y, weight_le (by omega) hy, h⟩

namespace FilteredLevels

variable {r : ℕ} {K : FilteredLevels.{u} r} {N : FilteredComplex.{v}} {hr : 0 + 1 < r}

/-- An **augmentation** gives a map to the total complex. -/
def augment (ε : N.Hom (K.obj ⟨0, Nat.lt_of_succ_lt hr⟩))
    (h : ∀ x, K.face 0 hr 0 (ε x) = K.face 0 hr 1 (ε x)) : N.Hom K.total where
  toFun :=
    { toFun x := fun
        | ⟨0, _⟩ => ε x
        | ⟨_ + 1, _⟩ => 0
      map_zero' := by
        funext ⟨p, hp⟩
        cases p with
        | zero => exact map_zero ε
        | succ p => rfl
      map_add' x y := by
        funext ⟨p, hp⟩
        cases p with
        | zero => exact map_add ε x y
        | succ p => exact (add_zero 0).symm }
  map_d' x := by
    symm
    funext ⟨p, hp⟩
    refine (K.totalD_apply _ _).trans ?_
    rcases p with _ | _ | p
    · exact (add_zero _).trans ((one_zsmul _).trans (ε.map_d x).symm)
    · rw [faceSum_succ, Fin.sum_univ_two]
      change (-1 : ℤ) ^ 1 • (K.obj ⟨0 + 1, hp⟩).d 0 +
        ((-1 : ℤ) ^ 0 • K.face 0 hr 0 (ε x) + (-1 : ℤ) ^ 1 • K.face 0 hr 1 (ε x)) = 0
      rw [h, map_zero]
      simp
    · rw [faceSum_succ]
      change (-1 : ℤ) ^ (p + 2) • (K.obj ⟨p + 1 + 1, hp⟩).d 0 +
        ∑ i : Fin (p + 1 + 2), (-1 : ℤ) ^ (i : ℕ) • K.face (p + 1) hp i 0 = 0
      simp
  map_mem' {n m x} hx := by
    refine mem_total_weight.2 fun ⟨p, hp⟩ => ?_
    cases p with
    | zero => simpa using ε.map_mem hx
    | succ p => exact zero_mem _

end FilteredLevels

namespace MapFunctor

variable {r : ℕ} {j : MapLevels r} {hr : 0 + 1 < r} {T : Arrow TopCat.{0}}
  {π : j.obj ⟨0, Nat.lt_of_succ_lt hr⟩ ⟶ T} (hπ : j.face 0 hr 0 ≫ π = j.face 0 hr 1 ≫ π)
  (F : MapFunctor.{v}) {G : MapFunctor.{w}}

/-- The map from the complex of a continuous map to the total complex of a semi-simplicial map over
it. -/
def augment : (F.obj T).globalComplex.Hom (F.levels j).global.total :=
  FilteredLevels.augment (K := (F.levels j).global) (hr := hr)
    { toFun := (F.map π).f
      map_d' := (F.map π).f_d
      map_mem' := (F.map π).f_mem }
    fun x => (F.map_comp (j.face 0 hr 0) π x).symm.trans
      ((congrArg (fun f => (F.map f).f x) hπ).trans (F.map_comp (j.face 0 hr 1) π x))

/-- The class that an element gives in the total complex of the Čech complexes has **weight at
most** `m`. -/
def HasWeight (n m : ℤ) (z : (F.obj T).A) : Prop :=
  ∃ m', (F.levels j).constHom.total (F.augment hπ z) ∈ (F.levels j).cech.total.coboundaries n m' m

variable {F} {n m l : ℤ} {z w : (F.obj T).A}

/-- A coboundary does not change the weight. -/
theorem hasWeight_add_d (hw : w ∈ (F.obj T).P Set.univ (n - 1) l) :
    F.HasWeight hπ n m (z + (F.obj T).d w) ↔ F.HasWeight hπ n m z := by
  let g (z : (F.obj T).globalComplex) : (F.levels j).cech.total :=
    (F.levels j).constHom.total (F.augment hπ z)
  have hg : g (z + (F.obj T).d w) = g z + (F.levels j).cech.total.d (g w) := by
    rw [← FilteredComplex.Hom.map_d, ← FilteredComplex.Hom.map_d, ← map_add, ← map_add]
  have hw' : g w ∈ (F.levels j).cech.total.weight (n - 1) l :=
    FilteredComplex.Hom.map_mem _ (FilteredComplex.Hom.map_mem _ hw)
  change (∃ m', g (z + (F.obj T).d w) ∈ _) ↔ ∃ m', g z ∈ _
  rw [hg]
  constructor
  · rintro ⟨m', h⟩
    obtain ⟨y, hy, h⟩ := FilteredComplex.mem_coboundaries.1 h
    refine ⟨max m' l, FilteredComplex.mem_coboundaries.2 ⟨y - g w,
      sub_mem (FilteredComplex.weight_le (le_max_left _ _) hy)
        (FilteredComplex.weight_le (le_max_right _ _) hw'), ?_⟩⟩
    convert h using 1
    rw [map_sub]
    abel
  · rintro ⟨m', h⟩
    obtain ⟨y, hy, h⟩ := FilteredComplex.mem_coboundaries.1 h
    refine ⟨max m' l, FilteredComplex.mem_coboundaries.2 ⟨y + g w,
      add_mem (FilteredComplex.weight_le (le_max_left _ _) hy)
        (FilteredComplex.weight_le (le_max_right _ _) hw'), ?_⟩⟩
    convert h using 1
    rw [map_add]
    abel

/-- **Local quasi-isomorphisms respect the weights** of the classes. -/
theorem hasWeight_app_iff [∀ p, T2Space (j.obj p).right] [∀ p, ParacompactSpace (j.obj p).right]
    {φ : F.Hom G} (h : ∀ p m, (φ.app (j.obj p)).IsLocalQuasiIso m)
    (hF : ∀ p, (F.obj (j.obj p)).IsBoundedBelow) (hG : ∀ p, (G.obj (j.obj p)).IsBoundedBelow)
    (hz : z ∈ (F.obj T).P Set.univ n l) (hdz : (F.obj T).d z = 0) :
    G.HasWeight hπ n m ((φ.app T).f z) ↔ F.HasWeight hπ n m z := by
  have hq : (φ.levels j).cech.total.IsQuasiIso := FilteredLevels.Hom.isQuasiIso_total fun p =>
    LocalComplex.Hom.isQuasiIso_cechHom (h p) (hF p) (hG p)
  have e : (φ.levels j).cech.total ((F.levels j).constHom.total (F.augment hπ z)) =
      (G.levels j).constHom.total (G.augment hπ ((φ.app T).f z)) := by
    funext ⟨p, hp⟩
    funext b x
    rcases p with _ | p
    · cases b with
      | zero => exact φ.app_map π z
      | succ b => exact map_zero (φ.app _).f
    · cases b with
      | zero => exact map_zero (φ.app _).f
      | succ b => exact map_zero (φ.app _).f
  rw [HasWeight, ← e]
  refine hq.exists_mem_coboundaries_iff (l := l)
    (FilteredComplex.Hom.map_mem _ (FilteredComplex.Hom.map_mem _ hz)) ?_
  rw [← FilteredComplex.Hom.map_d, ← FilteredComplex.Hom.map_d]
  exact (congrArg (fun z => (F.levels j).constHom.total (F.augment hπ z)) hdz).trans
    ((congrArg _ (map_zero _)).trans (map_zero _))

/-- If the complexes are fine, the weights are those in the total complex of the elements with the
conditions everywhere. -/
theorem hasWeight_iff_global (h : ∀ p, (F.obj (j.obj p)).IsFine)
    (hF : ∀ p, (F.obj (j.obj p)).IsBoundedBelow) (hz : z ∈ (F.obj T).P Set.univ n l)
    (hdz : (F.obj T).d z = 0) : F.HasWeight hπ n m z ↔
      ∃ m', F.augment hπ z ∈ (F.levels j).global.total.coboundaries n m' m := by
  have hq : (F.levels j).constHom.total.IsQuasiIso :=
    FilteredLevels.Hom.isQuasiIso_total fun p => (h p).isQuasiIso_constHom (hF p)
  refine hq.exists_mem_coboundaries_iff (l := l) (FilteredComplex.Hom.map_mem _ hz) ?_
  rw [← FilteredComplex.Hom.map_d]
  exact (congrArg (F.augment hπ) hdz).trans (map_zero _)

end MapFunctor

end FurtherNotions.DeligneWeight
