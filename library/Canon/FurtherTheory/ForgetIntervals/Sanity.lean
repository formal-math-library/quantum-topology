import Canon.FurtherTheory.ForgetIntervals
import Canon.Lemmas.Bordism.Higher.BoxVertex
import Canon.Lemmas.FurtherTheory.BordismLooping.HeightEquivalence
import Canon.Lemmas.HigherCat.EvaluationInvertible

/-!
# Tests for looped bordisms without their first intervals

A looped bordism keeps its manifold and its other intervals: the heights in the first directions
become the first coordinates in `ℝ^∞`. The intervals in these directions are forgotten, and without
such directions nothing is; several directions can be forgotten one after the other. Forgetting them
is a weak homotopy equivalence in every level. A bordism held at height `0` in the first directions
comes back, and up to homotopy no other map does this; so the diffeomorphism with the line does not
matter.
-/

namespace FurtherTheory

namespace ForgetIntervalsSanity

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open HigherBord.PBordGamma

variable {n d k m : ℕ}

/-- Without first directions nothing is forgotten. -/
theorem forgetIntervals_zero (n d : ℕ) : forgetIntervals n d 0 = 𝟙 (PBordGamma n d) := by
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun p => ?_))
  have h : ∀ x : TotalInf d L.unop.len, splitPoint (k := 0) (intervals p) x = x := fun x =>
    Prod.ext rfl (Prod.ext (funext fun i => splitPoint_addNat (k := 0) x i) rfl)
  exact PBordGamma.ext (funext fun j => IntSimplex.ext rfl rfl)
    (funext fun β => (congrArg (· ⁻¹' total p β) (funext h)).trans Set.preimage_id)

section Iterated

/-- Data without the first `k + 1` intervals, from those without the first one. -/
theorem withoutFirst_succ {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (q : (((PBordGamma n (d + (k + 1))).obj m).obj (op (loopIndex (k + 1) K.unop))).obj L)
    (p : (((PBordGamma n (d + k)).obj m).obj (op (loopIndex k K.unop))).obj L)
    (h : p.1 = withoutFirst (d := d + k) (k := 1) (K := op (loopIndex k K.unop)) q) :
    withoutFirst (k := k + 1) q = withoutFirst p := by
  obtain ⟨p, hp⟩ := p
  subst h
  exact Prod.ext (funext fun j => IntSimplex.ext rfl rfl) (funext fun β =>
    congrArg (· ⁻¹' total q β) (funext fun x => splitPoint_succ (intervals q) (fun _ => rfl) x))

/-- The tuple of `m` empty bordisms cut along `d` directions. -/
abbrev empties (n d m : ℕ) : NUpleSimplicialSpace.Obj ((PBordGamma n d).obj m) :=
  gammaBase (PBordGamma n d) (PBordGamma.empty n d 0) m

/-- Forgetting the intervals in one direction, for tuples of `m` bordisms. -/
noncomputable abbrev forgetOne (n d m : ℕ) :
    homSpace ((PBordGamma n (d + 1)).obj m) (empties n (d + 1) m) (empties n (d + 1) m) ⟶
      (PBordGamma n d).obj m :=
  (forgetIntervals n d 1).app m

/-- Empty bordisms stay empty. -/
theorem objMap_forgetOne (n d m : ℕ) :
    objMap (forgetOne n d m) (idHom ((PBordGamma n (d + 1)).obj m) (empties n (d + 1) m)) =
      empties n d m := by
  have h := congrArg (withoutFirst (n := n) (d := d) (k := 1) (K := op (zeroIndex d)))
    (homSpaceFst_idHom (X := (PBordGamma n (d + 1)).obj m) (x := empties n (d + 1) m))
  have he : ∀ (e : ℕ) (β : Fin m), total (empties n e m) β = ∅ := fun e β =>
    Set.eq_empty_of_forall_notMem fun z hz => (Set.mem_iUnion.1 hz).elim fun β _ => β.elim0
  refine PBordGamma.ext ((congrArg Prod.fst h).trans (funext fun j => IntSimplex.ext rfl rfl))
    ((congrArg Prod.snd h).trans (funext fun β => Eq.trans ?_ (he d β).symm))
  exact Set.eq_empty_of_forall_notMem fun z hz => (he (d + 1) β).subset hz.1.1

/-- As in the proof of Theorem 7.4, `k + 1` directions can be forgotten one after the other: first
one, in bordisms looped `k + 1` times, and then `k` in those that remain, which are looped `k`
times. -/
theorem forgetIntervals_succ (n d k m : ℕ) :
    (forgetIntervals n d (k + 1)).app (m : SegalGamma) =
      iteratedLoopingMap k (forgetOne n (d + k) m) (objMap_forgetOne n (d + k) m) ≫
        (forgetIntervals n d k).app (m : SegalGamma) := by
  refine NatTrans.ext (funext fun K => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (iteratedLoopingMap_app_comp_toCell k
    (forgetOne n (d + k) m) (objMap_forgetOne n (d + k) m) K.unop) L) x
  exact Subtype.ext (withoutFirst_succ _ _ (congrArg Subtype.val h))

end Iterated

section Looped

variable {K : Fin d → SimplexCategory} {L : SimplexCategoryᵒᵖ}
  (x : (((loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)).obj m).obj
    (op K)).obj L)

/-- The manifold is kept: its points correspond to those of the looped bordism, with the same
coordinates, except that the heights in the first directions have become the first coordinates in
`ℝ^∞`: higher points have larger ones. -/
theorem exists_bijOn_total (β : Fin m) :
    ∃ θ : TotalInf d L.unop.len → TotalInf (d + k) L.unop.len,
      Set.BijOn θ (total ((((forgetIntervals n d k).app m).app (op K)).app L x) β)
        (total ((iteratedLooping.toCell k _ _ K).app L x) β) ∧
      ∀ y, (θ y).1 = (fun a => y.1 (a + k)) ∧ (∀ j : Fin d, (θ y).2.1 (j.addNat k) = y.2.1 j) ∧
        (θ y).2.2 = y.2.2 ∧ ∀ y', y'.2.2 = y.2.2 → ∀ a : Fin k,
          ((θ y).2.1 (newDir d a) < (θ y').2.1 (newDir d a) ↔ y.1 a.rev < y'.1 a.rev) := by
  let q := (iteratedLooping.toCell k ((PBordGamma n (d + k)).obj m) (gammaBase _ _ m) K).app L x
  have hn : ∀ (y : TotalInf d L.unop.len) (a : Fin k), (splitPoint (intervals q) y).2.1
      (newDir d a) = ofLine (intervals q (newDir d a)) y.2.2 (y.1 a.rev) := fun y a =>
    splitPoint_of_lt y a.isLt
  refine ⟨splitPoint (intervals q), ⟨fun y hy => hy, (splitPoint_injective _).injOn, ?_⟩,
    fun y => ⟨rfl, splitPoint_addNat y, rfl, fun y' hy a => ?_⟩⟩
  · intro z hz
    have hb : ∀ a : Fin k, ∃ t, ofLine (intervals q (newDir d a)) z.2.2 t = z.2.1 (newDir d a) :=
      fun a => (range_ofLine _ _).superset (total_subset_box q β z hz (newDir d a))
    choose t ht using hb
    have e : splitPoint (intervals q) (fun a => if h : a < k then t (Fin.rev ⟨a, h⟩)
        else z.1 (a - k), fun j => z.2.1 (j.addNat k), z.2.2) = z := by
      refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
      · exact (dif_neg (by omega)).trans (congrArg z.1 (Nat.add_sub_cancel a k))
      · by_cases hi : (i : ℕ) < k
        · exact (hn _ ⟨i, hi⟩).trans ((congrArg _ ((dif_pos (Fin.rev ⟨(i : ℕ), hi⟩).isLt).trans
            (congrArg t (Fin.rev_rev _)))).trans (ht ⟨i, hi⟩))
        · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
          exact splitPoint_addNat _ j
    exact ⟨_, Set.mem_preimage.2 (e.symm ▸ hz), e⟩
  · rw [hn, hn, hy]
    exact (ofLine_strictMono _ _).lt_iff_lt

/-- The intervals in the other directions are kept. -/
theorem intervals_forgetIntervals (j : Fin d) (i : Fin ((K j).len + 1))
    (i' : Fin ((loopIndex k K (j.addNat k)).len + 1)) (h : (i' : ℕ) = i) :
    (intervals ((((forgetIntervals n d k).app m).app (op K)).app L x) j).a i =
        (intervals ((iteratedLooping.toCell k _ _ K).app L x) (j.addNat k)).a i' ∧
      (intervals ((((forgetIntervals n d k).app m).app (op K)).app L x) j).b i =
        (intervals ((iteratedLooping.toCell k _ _ K).app L x) (j.addNat k)).b i' := by
  obtain rfl : i' = castHom (len_loopIndex_addNat k K j).symm i := Fin.ext h
  exact ⟨rfl, rfl⟩

end Looped

/-- The intervals in the first directions are forgotten: looped empty bordisms that differ in these
only have the same image. -/
theorem not_injective_forgetIntervals (n d k : ℕ) :
    ¬ Function.Injective ((((forgetIntervals n d (k + 1)).app (0 : ℕ)).app
      (op (zeroIndex d))).app (op ⦋0⦌)) := by
  intro h
  let p := PBordGamma.empty n d 0
  let J : ∀ i, IntSimplex (loopIndex (k + 1) (zeroIndex d) i).len 0 := fun i =>
    if (i : ℕ) < k + 1 then IntSimplex.const _ _ 0 1 zero_lt_one
    else newIntervals (k + 1) (zeroIndex d) (intervals p) i
  let c : (((emptyCells n d (k + 1)).obj (0 : ℕ)).obj (op (zeroIndex d))).obj (op ⦋0⦌) :=
    ⟨⟨(J, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩,
      (hasEmptyBoundary_iff _).2 fun i hi j β => β.elim0⟩
  have hc := toCell_cellLooping (K := zeroIndex d) c
  have hp := toCell_cellLooping (K := zeroIndex d) (heightTuple (k + 1) p)
  have e := hc.symm.trans ((congrArg _ (@h _ _ (PBordGamma.ext
    (((congrArg (fun q => (withoutFirst q).1) hc).trans (funext fun j => ?_)).trans
      (congrArg (fun q => (withoutFirst q).1) hp).symm) (funext fun β => β.elim0)))).trans hp)
  · have h₀ : (newDir d (0 : Fin (k + 1)) : ℕ) < k + 1 := Nat.succ_pos k
    have h₁ : J (newDir d 0) = IntSimplex.const _ _ 0 1 zero_lt_one := if_pos h₀
    have h₂ := newIntervals_of_lt (zeroIndex d) (intervals p) (newDir d 0) h₀
    have h₃ := h₁.symm.trans ((congrArg (fun q => intervals q (newDir d 0)) e).trans h₂)
    have h₄ := congrArg (fun I : IntSimplex _ _ => I.a 0 (ExtSimplex.vertex 0)) h₃
    simp [IntSimplex.const, IntSimplex.gap] at h₄
  · exact congrArg (IntSimplex.reindex _) (if_neg (addNat_not_lt (k + 1) j))

/-- Theorem 7.4: in every level, and for any number of bordisms, it is a weak homotopy equivalence.
-/
theorem isWeakEquivalence_app (n d k m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((forgetIntervals n d k).app m).app K) :=
  isWeakEquivalence_forgetIntervals n d k m K

/-- A bordism that is held at height `0` in the first directions comes back, with `k` coordinates
`0` in front. -/
theorem forgetIntervals_heightMap {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K).obj L) :
    intervals ((((forgetIntervals n d k).app m).app K).app L
        ((((heightMap n d k).app m).app K).app L p)) = intervals p ∧
      ∀ β, total ((((forgetIntervals n d k).app m).app K).app L
        ((((heightMap n d k).app m).app K).app L p)) β =
          (fun x => ((shiftInf 0)^[k] x.1, x.2)) '' total p β := by
  have h : (((forgetIntervals n d k).app m).app K).app L
      ((((heightMap n d k).app m).app K).app L p) = (shiftPower 0 K k).app L p :=
    (congrArg (fun f => ((f.app (m : SegalGamma)).app K).app L p)
      (heightMap_comp_forgetIntervals n d k)).trans
        (congrArg (fun f => f.app L p) (shiftsGamma_app 0 m K k))
  rw [h]
  exact ⟨intervals_shiftPower 0 K p k, fun β => total_shiftPower 0 K p β k⟩

section Uniqueness

variable {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
  (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) (Z : (symmMonoidalFun (PBordGamma n d) T).Obj)

include kT

/-- Up to homotopy it is the only map `u` that gives bordisms held at height `0` back, as seen by
symmetric monoidal functors to a `Γ`-object with Kan levels. -/
theorem π₀_mk_precomp_eq_iff
    (u : loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0) ⟶ PBordGamma n d) :
    SSet.π₀.mk (X := (symmMonoidalFun _ T).core) (objMap (symmMonoidalFun.precomp u T) Z) =
        SSet.π₀.mk (objMap (symmMonoidalFun.precomp (forgetIntervals n d k) T) Z) ↔
      SSet.π₀.mk (X := (symmMonoidalFun _ T).core)
        (objMap (symmMonoidalFun.precomp (heightMap n d k ≫ u) T) Z) = SSet.π₀.mk Z := by
  have hs := isHeightEquivalence_heightMap n d k
  have h := hs.π₀_mk_precomp_forgetIntervals kT Z
  have hb := (isWeakEquivalence_precomp_app (heightMap n d k) (fun m K => (hs m K.unop).1) kT
    (op (zeroIndex d))).bijective_mapπ₀.1
  exact ⟨fun e => (congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp (heightMap n d k) T).app
    (op (zeroIndex d)))) e).trans h, fun e => hb (e.trans h.symm)⟩

/-- Multiplying the heights in the first directions by a factor, which identifies the open intervals
with bounded parts of the line only, gives a homotopic map. -/
theorem π₀_mk_precomp_foldLooping :
    SSet.π₀.mk (X := (symmMonoidalFun _ T).core)
        (objMap (symmMonoidalFun.precomp (foldLooping n d k) T) Z) =
      SSet.π₀.mk (objMap (symmMonoidalFun.precomp (forgetIntervals n d k) T) Z) := by
  refine (π₀_mk_precomp_eq_iff kT Z _).2 ?_
  have h : heightMap n d k ≫ foldLooping n d k = heightMap n d k ≫ forgetIntervals n d k :=
    (NatTrans.ext (funext fun m => NatTrans.ext (funext fun K =>
      (comp_foldLooping isAtHeightZero_heightMap).trans (shiftsGamma_app 0 m K k).symm))).trans
        (heightMap_comp_forgetIntervals n d k).symm
  rw [h]
  exact (isHeightEquivalence_heightMap n d k).π₀_mk_precomp_forgetIntervals kT Z

end Uniqueness

end ForgetIntervalsSanity

end FurtherTheory
