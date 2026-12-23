import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.DerivedGeometry.SmoothDescent.LabelledBaseChange
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Initial tuples of a smooth atlas

The tuples of the affines of a family of smooth points with given members form the fibre product
of these affines, which is an affine smooth over the prestack.  When semifree algebras model
animated algebras this stays true for the tuples over the dg points and over the affines of smooth
dg points: for every choice of members there is a strongly initial tuple over a smooth point.

## Main results

* `DerivedGeometry.Prestack.exists_atlasTuple_points`
* `DerivedGeometry.Prestack.exists_atlasTuple_dgPoints`
* `DerivedGeometry.Prestack.exists_atlasTuple_slice`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.MappingFamily (family toBase)
open CategoryTheory.Limits

namespace DerivedGeometry

section

variable {Y : SSet.{u + 1}} {ι : Type (u + 1)} (v : ι → Y _⦋0⦌)

/-- The member of the family at which a simplex of the atlas lies. -/
abbrev atlasLabel (m : SimplexCategoryᵒᵖ) (x : (sliceUnion v).obj m) : ι := x.1

/-- The tuples of the atlas with members `l`. -/
noncomputable abbrev atlasPart (n : SimplexCategory) (l : Fin (n.len + 1) → ι) :=
  labelledPart ((Functor.const (Discrete PUnit.{u + 2})).obj n) (sliceUnion.proj v) (atlasLabel v)
    (fun _ _ => rfl) ⟨⟨⟨⟩⟩, l⟩

/-- The image of the tuples of the atlas with members `l`. -/
noncomputable abbrev atlasPartImage (n : SimplexCategory) (l : Fin (n.len + 1) → ι) :
    (atlasPart v n l : SSet.{u + 1}) ⟶ Y :=
  labelledPartImage (e := (Functor.const (Discrete PUnit.{u + 2})).obj n) (c := atlasLabel v)
    (fun _ _ => rfl) (sliceUnion.proj v) ⟨⟨⟨⟩⟩, l⟩

variable {v}

/-- The affine of one member, as the tuples of length one. -/
theorem exists_isIso_atlasPart_zero (l : Fin (⦋0⦌.len + 1) → ι) :
    ∃ φ : altSlice (SSet.const (v (l 0)) : Δ[0] ⟶ Y) ⟶ (atlasPart v ⦋0⦌ l : SSet.{u + 1}),
      IsIso φ ∧ φ ≫ atlasPartImage v ⦋0⦌ l =
        altSlice.forget (SSet.const (v (l 0)) : Δ[0] ⟶ Y) := by
  let φ : altSlice (SSet.const (v (l 0)) : Δ[0] ⟶ Y) ⟶ (atlasPart v ⦋0⦌ l : SSet.{u + 1}) :=
    { app := fun m => ↾fun y =>
        ⟨⟨((altSlice.forget (SSet.const (v (l 0)) : Δ[0] ⟶ Y)).app m y, fun _ => ⟨l 0, y⟩),
          fun _ => rfl⟩, fun a => congrArg l (Fin.eq_zero a).symm⟩
      naturality := fun m m' θ => by
        refine ConcreteCategory.hom_ext _ _ fun y => ?_
        refine Subtype.ext ?_
        refine Subtype.ext ?_
        refine Prod.ext ?_ (funext fun _ => rfl)
        exact NatTrans.naturality_apply
          (altSlice.forget (SSet.const (v (l 0)) : Δ[0] ⟶ Y)) θ y }
  have : ∀ m, IsIso (φ.app m) := fun m => (isIso_iff_bijective _).2
    ⟨fun y y' h => eq_of_heq (Sigma.mk.inj_iff.1 (show (⟨l 0, y⟩ : (sliceUnion v).obj m) =
      ⟨l 0, y'⟩ from congrArg (fun p => p.1.1.2 0) h)).2, fun p => ?_⟩
  · exact ⟨φ, NatIso.isIso_of_isIso_app _, rfl⟩
  obtain ⟨⟨⟨y₀, a⟩, ha⟩, hl⟩ := p
  have hh : ∃ y, (⟨l 0, y⟩ : (sliceUnion v).obj m) = a 0 := by
    have h₀ : (a 0).1 = l 0 := hl 0
    generalize a 0 = b at h₀
    obtain ⟨i, y⟩ := b
    cases h₀
    exact ⟨y, rfl⟩
  obtain ⟨y, hy⟩ := hh
  refine ⟨y, Subtype.ext (Subtype.ext (Prod.ext ?_ (funext fun b => ?_)))⟩
  · exact (congrArg ((sliceUnion.proj v).app m) hy).trans (ha 0)
  · exact hy.trans (congrArg a (Fin.eq_zero b).symm)

/-- A tuple and a point of one more member, as a longer tuple. -/
theorem exists_isIso_atlasPart_succ (n : ℕ) (l : Fin (n + 2) → ι) :
    ∃ φ : (fibreProduct (atlasPartImage v ⦋n⦌ (Fin.init l))
        (altSlice.forget (SSet.const (v (l (Fin.last (n + 1)))) : Δ[0] ⟶ Y)) : SSet.{u + 1}) ⟶
        (atlasPart v ⦋n + 1⦌ l : SSet.{u + 1}),
      IsIso φ ∧ φ ≫ atlasPartImage v ⦋n + 1⦌ l =
        (fibreProduct _ _).ι ≫ fst _ _ ≫ atlasPartImage v ⦋n⦌ (Fin.init l) := by
  let F := fibreProduct (atlasPartImage v ⦋n⦌ (Fin.init l))
    (altSlice.forget (SSet.const (v (l (Fin.last (n + 1)))) : Δ[0] ⟶ Y))
  let T : ∀ m, (F : SSet.{u + 1}).obj m → Fin (n + 2) → (sliceUnion v).obj m := fun m w =>
    Fin.snoc (α := fun _ => (sliceUnion v).obj m) w.1.1.1.1.2 ⟨l (Fin.last (n + 1)), w.1.2⟩
  have hlast : ∀ m w, T m w (Fin.last (n + 1)) = ⟨l (Fin.last (n + 1)), w.1.2⟩ :=
    fun _ _ => Fin.snoc_last (α := fun _ => (sliceUnion v).obj _) _ _
  have hcast : ∀ m w (b : Fin (n + 1)), T m w b.castSucc = w.1.1.1.1.2 b :=
    fun _ _ b => Fin.snoc_castSucc (α := fun _ => (sliceUnion v).obj _) _ _ b
  have hproj : ∀ m w (a : Fin (n + 2)),
      (sliceUnion.proj v).app m (T m w a) = w.1.1.1.1.1 := fun m w a => by
    induction a using Fin.lastCases with
    | last => exact (congrArg ((sliceUnion.proj v).app m) (hlast m w)).trans w.2.symm
    | cast b => exact (congrArg ((sliceUnion.proj v).app m) (hcast m w b)).trans (w.1.1.1.2 b)
  have hlab : ∀ m w (a : Fin (n + 2)), (T m w a).1 = l a := fun m w a => by
    induction a using Fin.lastCases with
    | last => exact congrArg Sigma.fst (hlast m w)
    | cast b => exact (congrArg Sigma.fst (hcast m w b)).trans (w.1.1.2 b)
  let φ : (F : SSet.{u + 1}) ⟶ (atlasPart v ⦋n + 1⦌ l : SSet.{u + 1}) :=
    { app := fun m => ↾fun w => ⟨⟨(w.1.1.1.1.1, T m w), hproj m w⟩, hlab m w⟩
      naturality := fun m m' θ => by
        refine ConcreteCategory.hom_ext _ _ fun w => ?_
        refine Subtype.ext ?_
        refine Subtype.ext ?_
        refine Prod.ext rfl (funext fun (a : Fin (n + 2)) => ?_)
        change T m' ((F : SSet.{u + 1}).map θ w) a = (sliceUnion v).map θ (T m w a)
        induction a using Fin.lastCases with
        | last => rw [hlast, hlast]; rfl
        | cast b => rw [hcast, hcast]; rfl }
  have : ∀ m, IsIso (φ.app m) := fun m => (isIso_iff_bijective _).2 ⟨fun w w' h => ?_, fun p => ?_⟩
  · exact ⟨φ, NatIso.isIso_of_isIso_app _, rfl⟩
  · have hT : T m w = T m w' := congrArg (fun p => p.1.1.2) h
    have hi : w.1.1.1.1.2 = w'.1.1.1.1.2 := funext fun b =>
      (hcast m w b).symm.trans ((congrFun hT b.castSucc).trans (hcast m w' b))
    have hl := (hlast m w).symm.trans ((congrFun hT (Fin.last (n + 1))).trans (hlast m w'))
    exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext (Prod.ext
      (congrArg (fun p => p.1.1.1) h) hi))) (eq_of_heq (Sigma.mk.inj_iff.1 hl).2))
  obtain ⟨⟨⟨y₀, a⟩, ha⟩, hl⟩ := p
  have hh : ∃ y, (⟨l (Fin.last (n + 1)), y⟩ : (sliceUnion v).obj m) = a (Fin.last (n + 1)) := by
    have h₀ : (a (Fin.last (n + 1))).1 = l (Fin.last (n + 1)) := hl _
    generalize a (Fin.last (n + 1)) = b at h₀
    obtain ⟨i, y⟩ := b
    cases h₀
    exact ⟨y, rfl⟩
  obtain ⟨y, hy⟩ := hh
  refine ⟨⟨(⟨⟨(y₀, Fin.init a), fun b => ha _⟩, fun b => hl _⟩, y),
    ((congrArg ((sliceUnion.proj v).app m) hy).trans (ha _)).symm⟩,
    Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
  exact (congrArg (Fin.snoc (α := fun _ => (sliceUnion v).obj m) (Fin.init a)) hy).trans
    (Fin.snoc_init_self (α := fun _ => (sliceUnion v).obj m) a)

/-- A map isomorphic over the base to a left fibration is one. -/
theorem leftFibrations_of_isIso {A B : SSet.{u + 1}} {p : A ⟶ Y} {q : B ⟶ Y} (φ : A ⟶ B) [IsIso φ]
    (w : φ ≫ q = p) (hp : leftFibrations p) : leftFibrations q :=
  (MorphismProperty.cancel_left_of_respectsIso leftHornInclusions.rlp φ q).1
    (Eq.mpr (congrArg (fun f => leftHornInclusions.rlp f) w) hp)

end

namespace Prestack

variable {k : Type u} [CommRing k] {Y : Prestack k}

/-- The strongly initial vertices of a simplicial set over the points lie over smooth points as
soon as one of them does. -/
theorem isSmoothPoint_of_isStronglyInitial {A : SSet.{u + 1}} [Quasicategory Y.points]
    {p : A ⟶ Y.points} {x y : A _⦋0⦌} (hx : IsStronglyInitial x) (hy : IsStronglyInitial y)
    (h : IsSmoothPoint Y (p.app _ x)) : IsSmoothPoint Y (p.app _ y) := by
  obtain ⟨e⟩ := hx.nonempty_edge y
  exact h.of_isInvertibleEdge (e.map p) ((hx.isInvertibleEdge hy e).map p)

variable {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}

/-- **The tuples of smooth points with given members form an affine smooth over the prestack.** -/
theorem exists_atlasTuple_points [Quasicategory Y.points] (hv : ∀ i, IsSmoothPoint Y (v i))
    (n : SimplexCategory) (l : Fin (n.len + 1) → ι) :
    leftFibrations (atlasPartImage v n l) ∧
      ∃ x : (atlasPart v n l : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial x ∧
        IsSmoothPoint Y ((atlasPartImage v n l).app _ x) := by
  obtain ⟨n, rfl⟩ : ∃ m : ℕ, n = ⦋m⦌ := ⟨n.len, rfl⟩
  induction n with
  | zero =>
    obtain ⟨φ, hφ, hφw⟩ := exists_isIso_atlasPart_zero (v := v) l
    have hid := HomInitial.isStronglyInitial_identity (v (l 0))
    refine ⟨?_, _, (isStronglyInitial_app_iff_of_isIso φ _).2 hid, ?_⟩
    · have := hφ
      exact leftFibrations_of_isIso φ hφw (altSlice.leftFibrations_forget _)
    · have h := ConcreteCategory.congr_hom (NatTrans.congr_app hφw (op ⦋0⦌))
      exact Eq.mpr (congrArg (IsSmoothPoint Y) ((h _).trans (SSet.yonedaEquiv_const _))) (hv (l 0))
  | succ n ih =>
    obtain ⟨hL, x, hx, hxs⟩ := ih (Fin.init l)
    obtain ⟨φ, hφ, hφw⟩ := exists_isIso_atlasPart_succ (v := v) n l
    let fl := altSlice.forget (SSet.const (v (l (Fin.last (n + 1)))) : Δ[0] ⟶ Y.points)
    obtain ⟨w, hw, hws⟩ := exists_smooth_fibreProduct hL hx hxs (altSlice.leftFibrations_forget _)
      (HomInitial.isStronglyInitial_identity (v (l (Fin.last (n + 1)))))
      (Eq.mpr (congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const _)) (hv (l (Fin.last (n + 1)))))
    let i := (isPullback_fibreProduct (atlasPartImage v ⦋n⦌ (Fin.init l)) fl).isoPullback
    have hi : (i.inv ≫ φ) ≫ atlasPartImage v ⦋n + 1⦌ l =
        Limits.pullback.fst (atlasPartImage v ⦋n⦌ (Fin.init l)) fl ≫
          atlasPartImage v ⦋n⦌ (Fin.init l) := by
      rw [Category.assoc, hφw, ← Category.assoc (DerivedGeometry.fibreProduct _ fl).ι,
        ← Category.assoc i.inv, IsPullback.isoPullback_inv_fst]
    have := hφ
    refine ⟨leftFibrations_of_isIso (i.inv ≫ φ) hi
        (SSet.leftFibrations.fst_comp_pullback hL (altSlice.leftFibrations_forget _)),
      (i.inv ≫ φ).app _ w, (isStronglyInitial_app_iff_of_isIso (i.inv ≫ φ) _).2 hw, ?_⟩
    exact Eq.mpr (congrArg (IsSmoothPoint Y)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hi (op ⦋0⦌)) w)) hws

/-- A left fibration over the points with a strongly initial vertex over a smooth point has one,
over a smooth point, in its base change to the dg points. -/
theorem exists_smooth_pullback_point [Algebra ℚ k] [Quasicategory Y.points]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {A : SSet.{u + 1}} {p : A ⟶ Y.points}
    (hp : leftFibrations p) {x : A _⦋0⦌} (hx : IsStronglyInitial x)
    (hxs : IsSmoothPoint Y (p.app _ x)) :
    ∃ w : (Limits.pullback p (dgPoints.point Y) : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w ∧
      IsSmoothPoint Y ((dgPoints.point Y).app _
        ((Limits.pullback.snd p (dgPoints.point Y)).app _ w)) := by
  have ht : InfinityCat.IsEquivalence (dgPoints.point Y) := isEquivalence_dgPoints_fst hT Y
  obtain ⟨-, -, G, -, hG⟩ := id ht
  obtain ⟨hm, G', -, hj⟩ := (SSet.leftFibrations.isCoCartesianFibration hp)
    |>.exists_isEquivalence_lift_of_isPullback (IsPullback.of_hasPullback p _) ht hG.symm
  have hw := hj.isStronglyInitial_app hx
  refine ⟨_, hw, ?_⟩
  exact Eq.mp (congrArg (IsSmoothPoint Y) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (Limits.pullback.condition (f := p) (g := dgPoints.point Y))
        (op ⦋0⦌)) (G'.app (op ⦋0⦌) x)))
    (isSmoothPoint_of_isStronglyInitial (p := p) hx (hm.isStronglyInitial_app hw) hxs)

/-- The fibre product of two base changes to the dg points is the base change of the fibre
product. -/
theorem exists_isIso_pullback_pullback {A B : SSet.{u + 1}} (p : A ⟶ Y.points)
    (q : B ⟶ Y.points) {D : SSet.{u + 1}} (t : D ⟶ Y.points)
    (r : Limits.pullback p q ⟶ Y.points) (hr : Limits.pullback.fst p q ≫ p = r) :
    ∃ M : Limits.pullback r t ⟶
        Limits.pullback (Limits.pullback.snd p t) (Limits.pullback.snd q t),
      IsIso M ∧ M ≫ Limits.pullback.fst _ _ ≫ Limits.pullback.snd p t =
        Limits.pullback.snd r t := by
  let M : Limits.pullback r t ⟶
      Limits.pullback (Limits.pullback.snd p t) (Limits.pullback.snd q t) :=
    Limits.pullback.lift
      (Limits.pullback.lift (Limits.pullback.fst r t ≫ Limits.pullback.fst _ _)
        (Limits.pullback.snd r t) (by rw [Category.assoc, hr, Limits.pullback.condition]))
      (Limits.pullback.lift (Limits.pullback.fst r t ≫ Limits.pullback.snd _ _)
        (Limits.pullback.snd r t) (by
          rw [Category.assoc, ← Limits.pullback.condition (f := p) (g := q), hr,
            Limits.pullback.condition]))
      (by rw [Limits.pullback.lift_snd, Limits.pullback.lift_snd])
  have hPQ := Limits.pullback.condition (f := Limits.pullback.snd p t)
    (g := Limits.pullback.snd q t)
  let M' : Limits.pullback (Limits.pullback.snd p t) (Limits.pullback.snd q t) ⟶
      Limits.pullback r t :=
    Limits.pullback.lift
      (Limits.pullback.lift (Limits.pullback.fst _ _ ≫ Limits.pullback.fst p t)
        (Limits.pullback.snd (Limits.pullback.snd p t) (Limits.pullback.snd q t) ≫
          Limits.pullback.fst q t) (by
          rw [Category.assoc, Category.assoc, Limits.pullback.condition,
            Limits.pullback.condition, ← Category.assoc, hPQ, Category.assoc]))
      (Limits.pullback.fst _ _ ≫ Limits.pullback.snd p t) (by
        rw [← hr, Limits.pullback.lift_fst_assoc, Category.assoc, Category.assoc,
          Limits.pullback.condition])
  refine ⟨M, ⟨M', ?_, ?_⟩, ?_⟩
  · refine Limits.pullback.hom_ext (Limits.pullback.hom_ext ?_ ?_) ?_ <;>
    simp only [M, M', Category.assoc, Category.id_comp, Limits.pullback.lift_fst,
      Limits.pullback.lift_snd, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd_assoc]
  · refine Limits.pullback.hom_ext (Limits.pullback.hom_ext ?_ ?_)
      (Limits.pullback.hom_ext ?_ ?_) <;>
    simp only [M, M', Category.assoc, Category.id_comp, Limits.pullback.lift_fst,
      Limits.pullback.lift_snd, Limits.pullback.lift_fst_assoc]
    exact hPQ
  · simp only [M, Limits.pullback.lift_fst_assoc, Limits.pullback.lift_snd]

/-- **Fibre products of smooth affines over the dg points.** -/
theorem exists_smooth_fibreProduct_dgPoints [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {A B : SSet.{u + 1}}
    {p : A ⟶ (dgPoints Y : SSet.{u + 1})} {q : B ⟶ (dgPoints Y : SSet.{u + 1})}
    (hp : leftFibrations p) {a : A _⦋0⦌} (ha : IsStronglyInitial a)
    (has : IsSmoothPoint Y ((dgPoints.point Y).app _ (p.app _ a)))
    (hq : leftFibrations q) {b : B _⦋0⦌} (hb : IsStronglyInitial b)
    (hbs : IsSmoothPoint Y ((dgPoints.point Y).app _ (q.app _ b))) :
    ∃ w : (Limits.pullback p q : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial w ∧
      IsSmoothPoint Y ((dgPoints.point Y).app _ ((Limits.pullback.fst p q ≫ p).app _ w)) := by
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  have := quasicategory_dgPoints Y
  let t := dgPoints.point Y
  have ht : InfinityCat.IsEquivalence t := isEquivalence_dgPoints_fst hT Y
  have key : ∀ d : (dgPoints Y : SSet.{u + 1}) _⦋0⦌,
      ∃ l : (Limits.pullback (altSlice.forget (SSet.const (t.app _ d) : Δ[0] ⟶ Y.points)) t) _⦋0⦌,
        IsStronglyInitial l ∧ (Limits.pullback.snd _ t).app _ l = d := fun d => by
    obtain ⟨i, hi, ei⟩ := exists_isStronglyInitial_slice (t.app _ d)
    obtain ⟨-, -, G, -, hG⟩ := id ht
    have hl : (SSet.const i : Δ[0] ⟶ altSlice (SSet.const (t.app _ d) : Δ[0] ⟶ Y.points)) ≫
        altSlice.forget _ = SSet.const d ≫ t := by
      rw [SSet.const_comp, SSet.const_comp, ei]
    refine ⟨SSet.yonedaEquiv (Limits.pullback.lift _ _ hl), ?_, ?_⟩
    · refine ((SSet.leftFibrations.isCoCartesianFibration (altSlice.leftFibrations_forget
        (SSet.const (t.app _ d) : Δ[0] ⟶ Y.points))).exists_isEquivalence_lift_of_isPullback
          (IsPullback.of_hasPullback _ t) ht hG.symm).1.isStronglyInitial_of_app ?_
      rwa [← SSet.yonedaEquiv_comp, Limits.pullback.lift_fst, SSet.yonedaEquiv_const]
    · rw [← SSet.yonedaEquiv_comp, Limits.pullback.lift_snd, SSet.yonedaEquiv_const]
  let fa := altSlice.forget (SSet.const (t.app _ (p.app _ a)) : Δ[0] ⟶ Y.points)
  let fb := altSlice.forget (SSet.const (t.app _ (q.app _ b)) : Δ[0] ⟶ Y.points)
  have hfa : leftFibrations fa := altSlice.leftFibrations_forget _
  have hfb : leftFibrations fb := altSlice.leftFibrations_forget _
  obtain ⟨la, hla, ea⟩ := key (p.app _ a)
  obtain ⟨lb, hlb, eb⟩ := key (q.app _ b)
  obtain ⟨v, hv, hvs⟩ := exists_smooth_fibreProduct hfa
    (HomInitial.isStronglyInitial_identity _)
    (Eq.mpr (congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const _)) has) hfb
    (HomInitial.isStronglyInitial_identity _)
    (Eq.mpr (congrArg (IsSmoothPoint Y) (SSet.yonedaEquiv_const _)) hbs)
  obtain ⟨c, hc, hcs⟩ := exists_smooth_pullback_point hT
    (SSet.leftFibrations.fst_comp_pullback hfa hfb) hv hvs
  obtain ⟨M, hM, hMw⟩ := exists_isIso_pullback_pullback fa fb t _ rfl
  have := hM
  obtain ⟨w, hw, hwe⟩ := SSet.leftFibrations.exists_isStronglyInitial_pullback
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback fa t) hfa)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback fb t) hfb)
    hp hq hla hlb ha hb ea.symm eb.symm ((isStronglyInitial_app_iff_of_isIso M c).2 hc)
  refine ⟨w, hw, Eq.mpr (congrArg (fun d => IsSmoothPoint Y (t.app _ d)) (hwe.trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hMw (op ⦋0⦌)) c))) hcs⟩

/-- **There are initial tuples of a smooth atlas over smooth dg points.** -/
theorem exists_atlasTuple_dgPoints [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hv : ∀ i, IsSmoothPoint Y (v i))
    {I : Type (u + 1)} [SmallCategory I] (e : I ⥤ SimplexCategory) (j : LabelledIndex e ι) :
    leftFibrations (labelledPartImage (c := familyLabel (atlasLabel v) (sliceUnion.proj v)
        (dgPoints.point Y)) (fun _ _ => rfl) (toBase (sliceUnion.proj v) (dgPoints.point Y)) j) ∧
      ∃ x : (labelledPart e (toBase (sliceUnion.proj v) (dgPoints.point Y))
          (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
          (fun _ _ => rfl) j : SSet.{u + 1}) _⦋0⦌,
        IsStronglyInitial x ∧ IsSmoothPoint Y ((dgPoints.point Y).app _ x.1.1.1) := by
  have := animatedAlgebras.quasicategory k
  have := (Y.2 : SSet.leftFibrations Y.proj).innerFibration
  have : Quasicategory Y.points := SSet.quasicategory_of_innerFibration Y.proj
  obtain ⟨hL, x, hx, hxs⟩ := exists_atlasTuple_points hv (e.obj j.obj) j.label
  obtain ⟨ψ, hψ, hψw⟩ := exists_isIso_pullback_labelledPart (c := atlasLabel v)
    (fun _ _ => rfl) (sliceUnion.proj v) (dgPoints.point Y) j
  have := hψ
  obtain ⟨w, hw, hws⟩ := exists_smooth_pullback_point hT
    (p := labelledPartImage (e := e) (c := atlasLabel v) (fun _ _ => rfl) (sliceUnion.proj v) j)
    hL hx hxs
  refine ⟨leftFibrations_of_isIso ψ hψw
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u + 1}.rlp) _ _ hL),
    ψ.app _ w, (isStronglyInitial_app_iff_of_isIso ψ w).2 hw, ?_⟩
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψw (op ⦋0⦌)) w
  exact Eq.mpr (congrArg (fun d => IsSmoothPoint Y ((dgPoints.point Y).app _ d)) h) hws

/-- **There are initial tuples of a smooth atlas over smooth dg points in the affine of every
smooth dg point.** -/
theorem exists_atlasTuple_slice [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hv : ∀ i, IsSmoothPoint Y (v i))
    {I : Type (u + 1)} [SmallCategory I] (e : I ⥤ SimplexCategory)
    {z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (hz : IsSmoothPoint Y ((dgPoints.point Y).app _ z))
    (j : LabelledIndex e ι) :
    ∃ t : ((labelledTuples e (toBase (toBase (sliceUnion.proj v) (dgPoints.point Y))
          (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))))
        (familyLabel (familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
          (toBase (sliceUnion.proj v) (dgPoints.point Y))
          (altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))))
        (fun _ _ => rfl)).obj (op j)) _⦋0⦌,
      IsStronglyInitial t ∧ IsSmoothPoint Y ((dgPoints.point Y).app _
        ((altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))).app _
          t.1.1.1)) := by
  let g := altSlice.forget (SSet.const z : Δ[0] ⟶ (dgPoints Y : SSet.{u + 1}))
  have := quasicategory_dgPoints Y
  obtain ⟨hL, x, hx, hxs⟩ := exists_atlasTuple_dgPoints hT hv e j
  obtain ⟨ψ, hψ, hψw⟩ := exists_isIso_pullback_labelledPart
    (c := familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
    (fun _ _ => rfl) (toBase (sliceUnion.proj v) (dgPoints.point Y)) g j
  have := hψ
  obtain ⟨w, hw, hws⟩ := exists_smooth_fibreProduct_dgPoints hT hL hx hxs
    (altSlice.leftFibrations_forget _) (HomInitial.isStronglyInitial_identity z)
    (Eq.mpr (congrArg (fun d => IsSmoothPoint Y ((dgPoints.point Y).app _ d))
      (SSet.yonedaEquiv_const _)) hz)
  refine ⟨ψ.app _ w, (isStronglyInitial_app_iff_of_isIso ψ w).2 hw, ?_⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hψw (op ⦋0⦌)) w
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Limits.pullback.condition (f := labelledPartImage (e := e)
      (c := familyLabel (atlasLabel v) (sliceUnion.proj v) (dgPoints.point Y))
      (fun _ _ => rfl) (toBase (sliceUnion.proj v) (dgPoints.point Y)) j) (g := g)) (op ⦋0⦌)) w
  exact Eq.mpr (congrArg (fun d => IsSmoothPoint Y ((dgPoints.point Y).app _ d))
    ((congrArg (g.app _) h₁).trans h₂.symm)) hws

end Prestack

end DerivedGeometry
