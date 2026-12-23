/-
Complete convergence for cosimplicial spaces with an extra codegeneracy at the last vertex.
-/
import Canon.AlgebraicTopology.SimplicialObject.Bar
import Canon.Lemmas.ComplementaryLemmas.TotTower.ExtraCodegeneracy
import Canon.Lemmas.ComplementaryLemmas.TotTower.Exact
import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Complete convergence for cosimplicial spaces with an extra codegeneracy

The homotopy spectral sequence of the tower of total spaces of a cosimplicial space converges
completely if the cosimplicial space has an extra codegeneracy. An example is the space of maps out
of the bar resolution of an object over which the counit of the comonad has a section.

## Main statements

* `ComplementaryLemmas.PointedTower.convergesCompletely_of_retract`: a criterion for complete convergence.
* `ComplementaryLemmas.ExtraCodegeneracy.convergesCompletely`: complete convergence for an extra
  codegeneracy at the last vertex.
* `ComplementaryLemmas.ExtraCodegeneracy.bijective_toTot`: the homotopy groups of the total space.
* `ComplementaryLemmas.ExtraCodegeneracy.ofBarResolution`: the extra codegeneracy of a bar resolution.
-/

universe v u

open CategoryTheory Opposite
open scoped Simplicial unitInterval

noncomputable section

namespace ComplementaryLemmas

section Tower

namespace PointedTower

/-- Restricting classes in two steps is restricting once. -/
theorem basedHomotopyMap_restriction (T : ℕᵒᵖ ⥤ PointedTop.{u}) {i j k : ℕ} (h : j ≤ i) (h' : k ≤ j)
    (n : ℕ) (x : HomotopyGroup (Fin n) (T.obj (op i)) (T.obj (op i)).base) :
    basedHomotopyMap (restriction T h') n (basedHomotopyMap (restriction T h) n x) =
      basedHomotopyMap (restriction T (h'.trans h)) n x := by
  induction x using Quotient.inductionOn with
  | _ γ => exact congrArg Quotient.mk' (GenLoop.ext _ _ fun y => restriction_restriction T h h' _)

/-- A criterion for complete convergence: up to homotopy, restricting from a stage to a lower one
factors through one space over the tower. -/
theorem convergesCompletely_of_retract {T : ℕᵒᵖ ⥤ PointedTop.{u}} (c : Limits.Cone T)
    (n : ℕ) {S : Type*}
    (r : ∀ m, HomotopyGroup (Fin n) (T.obj (op (m + 1))) (T.obj (op (m + 1))).base → S)
    (t : S → HomotopyGroup (Fin n) c.pt c.pt.base)
    (hr : ∀ m x, r 0 (basedHomotopyMap (restriction T (Nat.le_add_left 1 m)) n x) = r m x)
    (ht : ∀ x, t (r 0 (toStage c 1 n x)) = x)
    (h : ∀ m k (hm : m ≤ k) x, toStage c m n (t (r k x)) =
      basedHomotopyMap (restriction T (hm.trans k.le_succ)) n x) : ConvergesCompletely c n := by
  refine ⟨fun x y hxy => ?_, fun x hx => ?_, fun s x hx => ?_⟩
  · rw [← ht x, hxy 1, ht]
  · have hx' (s : ℕ) : basedHomotopyMap (restriction T (Nat.le_add_left 1 s)) n (x (s + 1)) =
        x 1 := by
      induction s with
      | zero =>
        rw [← hx 1]
        exact basedHomotopyMap_restriction T (Nat.le_succ 1) (Nat.le_add_left 1 0) n (x 2)
      | succ s ih => rw [← ih, ← hx (s + 1), basedHomotopyMap_restriction]
    refine ⟨t (r 0 (x 1)), fun s => ?_⟩
    rw [← hx' s, hr, h s s le_rfl, hx]
  · obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx (s + 1) s.le_succ
    let w := basedHomotopyMap (fiberProj T (show s ≤ s + (s + 1) + 1 by omega)) n y
    refine ⟨t (r (s + (s + 1)) w), ?_, ?_⟩
    · rw [h (s + 1) _ (by omega), ← hy]
      induction y using Quotient.inductionOn with
      | _ γ => rfl
    · rw [h s _ (by omega)]
      exact restriction_fiberProj T _ n y

end PointedTower

end Tower

/-- The cosimplicial object in which the order of the cofaces and of the codegeneracies is reversed.
-/
def reversed {C : Type u} [Category.{v} C] (Y : CosimplicialObject C) : CosimplicialObject C :=
  SimplexCategory.rev ⋙ Y

theorem reversed_δ {C : Type u} [Category.{v} C] (Y : CosimplicialObject C) {k : ℕ}
    (i : Fin (k + 2)) : (reversed Y).δ i = Y.δ i.rev :=
  congrArg Y.map (SimplexCategory.rev_map_δ i)

/-- The family in which the order of the vertices of all simplices is reversed, for a map to a
cosimplicial space that reverses the order of the cofaces. -/
def TotFamily.reverse {Y Y' : CosimplicialObject TopCat.{u}} {M : ℕ∞}
    (φ : ∀ k, C(Y.obj ⦋k⦌, Y'.obj ⦋k⦌))
    (hφ : ∀ k (i : Fin (k + 2)) x, φ (k + 1) ((Y.δ i).hom x) = (Y'.δ i.rev).hom (φ k x)) :
    C(TotFamily Y M, TotFamily Y' M) where
  toFun f := ⟨fun k => (φ k.1).comp ((f.1 k).comp ⟨stdSimplex.map Fin.rev,
      stdSimplex.continuous_map _⟩), fun k h i z => by
    have e : stdSimplex.map Fin.rev (stdSimplex.map i.succAbove z) =
        stdSimplex.map i.rev.succAbove (stdSimplex.map Fin.rev z) := by
      simp only [stdSimplex.map_comp_apply]
      congr 1
      funext j
      simp [Fin.succAbove_rev_left]
    have h2 := hφ k i.rev (f.1 ⟨k, (Nat.cast_lt.2 k.lt_succ_self).trans h⟩
      (stdSimplex.map Fin.rev z))
    rw [Fin.rev_rev] at h2
    refine Eq.trans ?_ h2
    change φ (k + 1) (f.1 ⟨k + 1, h⟩ (stdSimplex.map Fin.rev (stdSimplex.map i.succAbove z))) = _
    rw [e, f.2 k h]⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k =>
    ((ContinuousMap.continuous_postcomp (φ k.1)).comp (ContinuousMap.continuous_precomp _)).comp
      ((continuous_apply k).comp continuous_subtype_val)) _

namespace ExtraCodegeneracy

variable {X : TopCat.{u}} {Y : CosimplicialObject TopCat.{u}}
  {ε : (CosimplicialObject.const TopCat).obj X ⟶ reversed Y} (e : ExtraCodegeneracy ε) {M N : ℕ∞}

/-- The homotopy that moves the maps of a family towards the value at the level `0`, for an extra
codegeneracy at the last vertex. -/
def contractLast (h : N + 1 ≤ M) : C(TotFamily Y M × I, TotFamily Y N) :=
  (TotFamily.reverse (Y := reversed Y) (Y' := Y) (fun _ => .id _) fun k i x => by
    rw [reversed_δ]; rfl).comp ((e.contract h).comp
      ((TotFamily.reverse (Y := Y) (Y' := reversed Y) (fun _ => .id _) fun k i x => by
        rw [reversed_δ, Fin.rev_rev]; rfl).prodMap (.id I)))

theorem map_rev_rev {k : ℕ} (z : stdSimplex ℝ (Fin (k + 1))) :
    stdSimplex.map Fin.rev (stdSimplex.map Fin.rev z) = z := by
  rw [stdSimplex.map_comp_apply, Fin.rev_involutive.comp_self, stdSimplex.map_id_apply]

theorem contractLast_zero (h : N + 1 ≤ M) (f : TotFamily Y M) :
    e.contractLast h (f, 0) = TotFamily.restrict (le_self_add.trans h) f := by
  refine Subtype.ext (funext fun k => ContinuousMap.ext fun z => ?_)
  change (e.contract h (_, 0)).1 k (stdSimplex.map Fin.rev z) = _
  rw [contract_zero]
  exact congrArg (f.1 ⟨k.1, _⟩) (map_rev_rev z)

theorem contractLast_one (h : N + 1 ≤ M) (h0 : ((0 : ℕ) : ℕ∞) < M) (f : TotFamily Y M)
    (k : {k : ℕ // (k : ℕ∞) < N}) (z : stdSimplex ℝ (Fin (k.1 + 1)))
    (w : stdSimplex ℝ (Fin (0 + 1))) :
    (e.contractLast h (f, 1)).1 k z = (ε.app ⦋k.1⦌).hom (e.first.hom (f.1 ⟨0, h0⟩ w)) := by
  refine (e.contract_one h _ h0 k (stdSimplex.map Fin.rev z) w).trans ?_
  exact congrArg (fun w => (ε.app ⦋k.1⦌).hom (e.first.hom (f.1 ⟨0, h0⟩ w)))
    (Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _)

/-- The family of constant maps at the images of a point of `X` is fixed. -/
theorem contractLast_const (h : N + 1 ≤ M) (x : X) (f : TotFamily Y M)
    (hf : ∀ k z, f.1 k z = (ε.app ⦋k.1⦌).hom x) (t : I) :
    e.contractLast h (f, t) = TotFamily.restrict (le_self_add.trans h) f := by
  refine Subtype.ext (funext fun k => ContinuousMap.ext fun z => ?_)
  have h1 : ε.app ⦋k.1 + 1⦌ = ε.app ⦋k.1⦌ ≫ (reversed Y).δ 0 :=
    (Category.id_comp _).symm.trans (ε.naturality (SimplexCategory.δ 0))
  have h2 : ε.app ⦋k.1 + 1⦌ ≫ e.shift k.1 = ε.app ⦋k.1⦌ := by
    rw [h1, Category.assoc, e.δ_zero_shift, Category.comp_id]
  exact (congrArg (e.shift k.1).hom (hf ⟨k.1 + 1, succ_lt h k.2⟩ _)).trans
    ((ConcreteCategory.congr_hom h2 x).trans
      (hf ⟨k.1, k.2.trans_le (le_self_add.trans h)⟩ z).symm)

/-- The map from `X` to the families for `k < N`: a point goes to the constant maps at its images.
-/
def toFamily (ε : (CosimplicialObject.const TopCat).obj X ⟶ reversed Y) (N : ℕ∞) :
    C(X, TotFamily Y N) where
  toFun x := ⟨fun k => .const _ ((ε.app ⦋k.1⦌).hom x), fun k _ i _ => by
    have h := ConcreteCategory.congr_hom (ε.naturality (SimplexCategory.δ (n := k) i.rev)) x
    refine h.trans (congrArg (fun g => TopCat.Hom.hom g ((ε.app ⦋k⦌).hom x)) ?_)
    exact (reversed_δ Y i.rev).trans (congrArg Y.δ (Fin.rev_rev i))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun k =>
    ContinuousMap.continuous_const'.comp (ε.app ⦋k.1⦌).hom.continuous) _

section Based

variable {x : X} {b : TotFamily Y ⊤} (hb : ∀ k z, b.1 k z = (ε.app ⦋k.1⦌).hom x) (n : ℕ)

/-- The map from `X`, based at `x`, to the total space, based at the images of `x`. -/
def toTot : (⟨X, x⟩ : PointedTop.{u}) ⟶ (totCone b).pt :=
  ⟨toFamily ε ⊤, Subtype.ext (funext fun k => ContinuousMap.ext fun z => (hb k z).symm)⟩

/-- The map from the total space to `X` that an extra codegeneracy defines. -/
def ofTot : (totCone b).pt ⟶ (⟨X, x⟩ : PointedTop.{u}) :=
  ⟨e.first.hom.comp (TotFamily.head (ENat.natCast_lt_top 0)),
    (congrArg e.first.hom (hb _ _)).trans (ConcreteCategory.congr_hom e.app_first x)⟩

theorem toTot_ofTot (c : HomotopyGroup (Fin n) (totCone b).pt (totCone b).pt.base) :
    basedHomotopyMap (toTot hb) n (basedHomotopyMap (e.ofTot hb) n c) = c := by
  rw [← basedHomotopyMap_comp, ← basedHomotopyMap_eq_of_homotopy (𝟙 (totCone b).pt)
    (e.ofTot hb ≫ toTot hb) ((e.contractLast (M := ⊤) (N := ⊤) (by simp)).comp .prodSwap)
    (e.contractLast_zero _)
    (fun f => Subtype.ext (funext fun k => ContinuousMap.ext fun z =>
      e.contractLast_one _ (ENat.natCast_lt_top 0) f k z _)) (e.contractLast_const _ x b hb) n,
    basedHomotopyMap_id]

include e in
/-- For a coaugmentation `X → Y` with an extra codegeneracy at the last vertex, the total space of
`Y` has the homotopy groups of `X`. -/
theorem bijective_toTot : Function.Bijective (basedHomotopyMap (toTot hb) n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨basedHomotopyMap (e.ofTot hb) n, fun c => ?_,
    e.toTot_ofTot hb n⟩
  induction c using Quotient.inductionOn with
  | _ γ =>
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun y =>
      ConcreteCategory.congr_hom e.app_first (γ y))

include e hb in
/-- The homotopy spectral sequence of a cosimplicial space with an extra codegeneracy at the last
vertex, based at the images of a point of `X`, converges completely. -/
theorem convergesCompletely : PointedTower.ConvergesCompletely (totCone b) n := by
  have h0 (m : ℕ) : ((0 : ℕ) : ℕ∞) < min ((m + 1 : ℕ) : ℕ∞) ⊤ := by simp
  let r (m : ℕ) : (totTower b).obj (op (m + 1)) ⟶ (⟨X, x⟩ : PointedTop.{u}) :=
    ⟨e.first.hom.comp (TotFamily.head (h0 m)), (e.ofTot hb).2⟩
  refine PointedTower.convergesCompletely_of_retract (totCone b) n
    (fun m => basedHomotopyMap (r m) n) (basedHomotopyMap (toTot hb) n) (fun m c => ?_)
    (fun c => ?_) (fun m k hm c => ?_)
  · induction c using Quotient.inductionOn with
    | _ γ => rfl
  · refine Eq.trans ?_ (e.toTot_ofTot hb n c)
    induction c using Quotient.inductionOn with
    | _ γ => rfl
  · have hmk : min (m : ℕ∞) ⊤ + 1 ≤ min ((k + 1 : ℕ) : ℕ∞) ⊤ := by simpa using hm
    refine Eq.trans ?_ (basedHomotopyMap_eq_of_homotopy
      (PointedTower.restriction (totTower b) (hm.trans k.le_succ))
      (r k ≫ toTot hb ≫ (totCone b).π.app (op m)) ((e.contractLast hmk).comp .prodSwap)
      (e.contractLast_zero _) (fun f => Subtype.ext (funext fun k => ContinuousMap.ext fun z =>
        e.contractLast_one _ (h0 _) f k z _))
      (e.contractLast_const _ x (TotFamily.restrict (min_le_right _ _) b)
        fun k => hb ⟨k.1, ENat.natCast_lt_top k.1⟩) n c).symm
    rw [basedHomotopyMap_comp, basedHomotopyMap_comp]
    rfl

end Based

end ExtraCodegeneracy

section Bar

variable {D : Type u} [Category.{v} D] (G : Comonad D) {X : D} (s : X ⟶ G.obj X)

/-- The maps `Gᵏ s : Gᵏ X → Gᵏ⁺¹ X`. -/
def barSection (k : ℕ) : G.barObj X k ⟶ G.barObj X (k + 1) :=
  Nat.rec (motive := fun k => G.barObj X k ⟶ G.barObj X (k + 1)) s (fun _ f => G.map f) k

variable {s}

theorem barSection_comp_barFace_last (hs : s ≫ G.ε.app X = 𝟙 X) (k : ℕ) :
    barSection G s k ≫ G.barFace X k (Fin.last k) = 𝟙 _ := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    change G.map _ ≫ G.map _ = _
    rw [← G.map_comp]
    exact (congrArg G.map ih).trans (G.map_id _)

variable (s) in
theorem barSection_comp_barFace_castSucc (k : ℕ) (i : Fin (k + 1)) :
    barSection G s (k + 1) ≫ G.barFace X (k + 1) i.castSucc =
      G.barFace X k i ≫ barSection G s k := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact G.ε.naturality s
  | succ k ih =>
    induction i using Fin.cases with
    | zero => exact G.ε.naturality _
    | succ i =>
      change G.map _ ≫ G.map _ = G.map _ ≫ G.map _
      rw [← G.map_comp, ← G.map_comp]
      exact congrArg G.map (ih i)

theorem reversed_rightOp_δ (A : SimplicialObject D) {k : ℕ} (i : Fin (k + 2)) :
    CosimplicialObject.δ (reversed A.rightOp) i = (A.δ i.rev).op :=
  congrArg (fun g : ⦋k⦌ ⟶ ⦋k + 1⦌ => (A.map g.op).op) (SimplexCategory.rev_map_δ i)

theorem hom_comp_isoRight (B : G.BarResolution X) :
    B.toAugmented.hom.app (op ⦋0⦌) ≫ B.isoRight.hom =
      Iso.homCongr (B.iso 0).symm (Iso.refl X) (G.barFace X 0 0) := by
  rw [B.hom_eq]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) B.isoRight.inv_hom_id)))

/-- If the counit `GX → X` of a comonad has a section, then the bar resolution `Gⁿ⁺¹X → X` has an
extra degeneracy at the last vertex, which is an extra codegeneracy in the opposite category. -/
def ExtraCodegeneracy.ofBarResolution (hs : s ≫ G.ε.app X = 𝟙 X) (B : G.BarResolution X) :
    ExtraCodegeneracy (X := op X) (Y := reversed B.toAugmented.left.rightOp)
      { app := fun k => (B.toAugmented.hom.app (op k) ≫ B.isoRight.hom).op
        naturality := fun _ _ g => (Category.id_comp _).trans (congrArg Quiver.Hom.op
          ((congrArg (· ≫ B.isoRight.hom) ((Category.comp_id _).symm.trans
            (B.toAugmented.hom.naturality (SimplexCategory.rev.map g).op).symm)).trans
              (Category.assoc _ _ _))) } where
  first := (Iso.homCongr (Iso.refl X) (B.iso 0).symm s).op
  shift k := (Iso.homCongr (B.iso k).symm (B.iso (k + 1)).symm (barSection G s (k + 1))).op
  app_first := by
    have h : Iso.homCongr (Iso.refl X) (B.iso 0).symm s ≫
        B.toAugmented.hom.app (op ⦋0⦌) ≫ B.isoRight.hom = 𝟙 _ := by
      rw [hom_comp_isoRight]
      exact (Iso.homCongr_comp _ _ _ _ _).symm.trans ((congrArg _ hs).trans
        (Iso.homCongr_refl _))
    exact congrArg Quiver.Hom.op h
  δ_one_shift := by
    have h : Iso.homCongr (B.iso 0).symm (B.iso 1).symm (barSection G s 1) ≫
        B.toAugmented.left.δ (n := 0) 0 = (B.toAugmented.hom.app (op ⦋0⦌) ≫ B.isoRight.hom) ≫
          Iso.homCongr (Iso.refl X) (B.iso 0).symm s := by
      rw [hom_comp_isoRight, B.δ_eq]
      exact (Iso.homCongr_comp _ (B.iso 1).symm (B.iso 0).symm _ _).symm.trans ((congrArg _
        (barSection_comp_barFace_castSucc G s 0 0)).trans
          (Iso.homCongr_comp (B.iso 0).symm (Iso.refl X) _ _ _))
    exact (congrArg (· ≫ _) (reversed_rightOp_δ B.toAugmented.left 1)).trans
      (congrArg Quiver.Hom.op h)
  δ_zero_shift k := by
    have h : Iso.homCongr (B.iso k).symm (B.iso (k + 1)).symm (barSection G s (k + 1)) ≫
        B.toAugmented.left.δ (n := k) (Fin.last (k + 1)) = 𝟙 _ := by
      rw [B.δ_eq]
      refine (Iso.homCongr_comp (B.iso k).symm (B.iso (k + 1)).symm (B.iso k).symm _ _).symm.trans
        ((congrArg _ (barSection_comp_barFace_last G hs (k + 1))).trans ?_)
      simp
    exact (congrArg (· ≫ _) (reversed_rightOp_δ B.toAugmented.left 0)).trans
      (congrArg Quiver.Hom.op h)
  δ_succ_shift k i := by
    have h : Iso.homCongr (B.iso (k + 1)).symm (B.iso (k + 2)).symm (barSection G s (k + 2)) ≫
        B.toAugmented.left.δ (n := k + 1) i.rev.castSucc = B.toAugmented.left.δ i.rev ≫
          Iso.homCongr (B.iso k).symm (B.iso (k + 1)).symm (barSection G s (k + 1)) := by
      rw [B.δ_eq, B.δ_eq]
      exact (Iso.homCongr_comp _ (B.iso (k + 2)).symm (B.iso (k + 1)).symm _ _).symm.trans
        ((congrArg _ (barSection_comp_barFace_castSucc G s (k + 1) i.rev)).trans
          (Iso.homCongr_comp (B.iso (k + 1)).symm (B.iso k).symm _ _ _))
    refine (congrArg (· ≫ _) ((reversed_rightOp_δ B.toAugmented.left i.succ).trans
      (congrArg (fun j => (B.toAugmented.left.δ j).op) (Fin.rev_succ i)))).trans
        ((congrArg Quiver.Hom.op h).trans ?_)
    exact congrArg (_ ≫ ·) (reversed_rightOp_δ B.toAugmented.left i).symm

end Bar

end ComplementaryLemmas
