import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictGluing
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.WeakHom

/-!
# Binding squares of an arrow

Binding data of an arrow `e` of cells between the images of two points below consist of an edge
below, arrows from its two ends to the two points, and two squares which paste to the degenerate
square of their side, linked to `e` by these arrows. Both halves of the sources of the data of
an object are of this kind. The data pass to families and move along arrows of the two points.

## Main definitions and results

* `HigherCat.PointedMorita.BindingData`
* `HigherCat.PointedMorita.BindingData.families`, `HigherCat.PointedMorita.BindingData.move`
* `HigherCat.PointedMorita.BindingData.moveLeft`, `HigherCat.PointedMorita.BindingData.moveRight`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita

open SquareData

/-- An edge with two binding squares, linked to an arrow between two points. -/
structure BindingData {C₀ C : SquareData.{u}} (U : C₀.Hom C) (e : C.Mor 0) (X Z : C₀.Ob 0) :
    Type u where
  /-- The edge. -/
  E : C₀.Ob 1
  /-- The arrow from the near end of the edge. -/
  p : C₀.Mor 0
  /-- The arrow from the far end of the edge. -/
  o : C₀.Mor 0
  src_p : C₀.src p = C₀.res (vtx ![0]) E
  src_o : C₀.src o = C₀.res (vtx ![1]) E
  tgt_p : C₀.tgt p = X
  tgt_o : C₀.tgt o = Z
  /-- The binding square. -/
  f : C.Mor 1
  /-- The reversed binding square. -/
  f' : C.Mor 1
  src_f : C.src f = U.ob E
  tgt_f : C.tgt f = C.deg 1 (U.ob (C₀.src o))
  f₁ : C.resM (vtx ![1]) f = C.one (U.ob (C₀.src o))
  src_f' : C.src f' = C.deg 1 (U.ob (C₀.src p))
  tgt_f' : C.tgt f' = C.src f
  f'₀ : C.resM (vtx ![0]) f' = C.one (U.ob (C₀.src p))
  f'₁ : C.resM (vtx ![1]) f' = C.resM (vtx ![0]) f
  paste : ∀ h, C.comp f' f h = C.degM 1 (C.resM (vtx ![0]) f)
  link : ∀ h h', C.comp (U.mor p) e h = C.comp (C.resM (vtx ![0]) f) (U.mor o) h'

namespace BindingData

/-- Binding data of chains give binding data of their families. -/
def families {E₀ E : WeakCalculus.{u}} {V : E₀.Hom E} {e : E.Mor 0} {X Z : E₀.Ob 0}
    (L : BindingData V.toHom e X Z) :
    BindingData V.families (WeakCalculus.FamilyHom.of e) (WeakCalculus.Family.of X)
      (WeakCalculus.Family.of Z) := by
  have hV : ∀ {k : ℕ} (a : E₀.Mor k), V.familyHom (WeakCalculus.FamilyHom.of a) =
      WeakCalculus.FamilyHom.of (V.mor a) := fun a =>
    WeakCalculus.FamilyHom.ext_id
      ((V.family_of _).trans (congrArg WeakCalculus.Family.of (V.src_mor a).symm))
      ((V.family_of _).trans (congrArg WeakCalculus.Family.of (V.tgt_mor a).symm))
      (V.mor_resM _ a)
  have hr : ∀ {k l : ℕ} (θ : ⦋k⦌ ⟶ ⦋l⦌) (a : E.Mor l),
      E.families.resM θ (WeakCalculus.FamilyHom.of a) = WeakCalculus.FamilyHom.of (E.resM θ a) :=
    fun θ a => WeakCalculus.FamilyHom.restrict_of θ a
  have hd : ∀ {k : ℕ} (x : E₀.Ob 0), E.families.deg k (V.family (WeakCalculus.Family.of x)) =
      WeakCalculus.Family.of (E.deg k (V.ob x)) := fun x => by
    rw [V.family_of]
    exact WeakCalculus.Family.restrict_of _ _
  have h1 : ∀ x : E₀.Ob 0, WeakCalculus.FamilyHom.of (E.one (V.ob x)) =
      E.families.one (V.family (WeakCalculus.Family.of x)) := fun x => by
    rw [V.family_of]
    exact WeakCalculus.FamilyHom.of_one _
  exact
  { E := WeakCalculus.Family.of L.E
    p := WeakCalculus.FamilyHom.of L.p
    o := WeakCalculus.FamilyHom.of L.o
    src_p := (congrArg WeakCalculus.Family.of L.src_p).trans
      (WeakCalculus.Family.restrict_of _ _).symm
    src_o := (congrArg WeakCalculus.Family.of L.src_o).trans
      (WeakCalculus.Family.restrict_of _ _).symm
    tgt_p := congrArg WeakCalculus.Family.of L.tgt_p
    tgt_o := congrArg WeakCalculus.Family.of L.tgt_o
    f := WeakCalculus.FamilyHom.of L.f
    f' := WeakCalculus.FamilyHom.of L.f'
    src_f := (congrArg WeakCalculus.Family.of L.src_f).trans (V.family_of L.E).symm
    tgt_f := (congrArg WeakCalculus.Family.of L.tgt_f).trans (hd _).symm
    f₁ := (hr _ _).trans ((congrArg WeakCalculus.FamilyHom.of L.f₁).trans (h1 _))
    src_f' := (congrArg WeakCalculus.Family.of L.src_f').trans (hd _).symm
    tgt_f' := congrArg WeakCalculus.Family.of L.tgt_f'
    f'₀ := (hr _ _).trans ((congrArg WeakCalculus.FamilyHom.of L.f'₀).trans (h1 _))
    f'₁ := (hr _ _).trans ((congrArg WeakCalculus.FamilyHom.of L.f'₁).trans (hr _ _).symm)
    paste := fun h => by
      have k : E.tgt L.f' = E.src L.f := L.tgt_f'
      refine Eq.trans ?_ (congrArg (E.families.degM 1) (hr _ _).symm)
      refine (WeakCalculus.FamilyHom.of_comp L.f' L.f k).symm.trans ?_
      rw [L.paste k]
      exact (hr _ _).symm
    link := fun h h' => by
      have k : E.tgt (V.mor L.p) = E.src e := by
        rw [V.tgt_mor]
        have := congrArg (fun x : WeakCalculus.Family E 0 => x.pt (𝟙 _)) h
        simpa [WeakCalculus.families, WeakCalculus.Hom.families, WeakCalculus.Hom.familyHom,
          WeakCalculus.FamilyHom.of, WeakCalculus.Family.of, E.res_id, ← V.ob_res,
          E₀.res_id] using this
      have k' : E.tgt (E.resM (vtx ![0]) L.f) = E.src (V.mor L.o) := by
        rw [E.tgt_resM, L.tgt_f, E.res_deg, E.deg_zero, V.src_mor]
      exact (E.families.comp_congr (hV _) rfl h).trans
        ((WeakCalculus.FamilyHom.of_comp _ _ k).symm.trans
          ((congrArg WeakCalculus.FamilyHom.of (L.link k k')).trans
            ((WeakCalculus.FamilyHom.of_comp _ _ k').trans
              (E.families.comp_congr (hr _ _).symm (hV _).symm (congrArg WeakCalculus.Family.of k'))))) }

/-- Binding data move along arrows of the two points. -/
def move {C₀ C : SquareData.{u}} {U : C₀.Hom C} {e e' : C.Mor 0} {X Z : C₀.Ob 0}
    (L : BindingData U e X Z) (a b : C₀.Mor 0) (ha : C₀.src a = X) (hb : C₀.src b = Z)
    (hs : C.src e = U.ob X)
    (hc : C.Commutes (U.mor a) e' e (U.mor b)) :
    BindingData U e' (C₀.tgt a) (C₀.tgt b) := by
  have hp : C₀.tgt L.p = C₀.src a := L.tgt_p.trans ha.symm
  have ho : C₀.tgt L.o = C₀.src b := L.tgt_o.trans hb.symm
  exact
  { L with
    p := C₀.comp L.p a hp
    o := C₀.comp L.o b ho
    src_p := (C₀.src_comp _ _ _).trans L.src_p
    src_o := (C₀.src_comp _ _ _).trans L.src_o
    tgt_p := C₀.tgt_comp _ _ _
    tgt_o := C₀.tgt_comp _ _ _
    tgt_f := by rw [C₀.src_comp]; exact L.tgt_f
    f₁ := by rw [C₀.src_comp]; exact L.f₁
    src_f' := by rw [C₀.src_comp]; exact L.src_f'
    f'₀ := by rw [C₀.src_comp]; exact L.f'₀
    link := fun h h' => by
      obtain ⟨k, k', e₁⟩ := hc
      have h₁ : C.tgt (U.mor L.p) = C.src e := by rw [U.tgt_mor, L.tgt_p, hs]
      have h₂ : C.tgt (C.resM (vtx ![0]) L.f) = C.src (U.mor L.o) := by
        rw [C.tgt_resM, L.tgt_f, C.res_deg, C.deg_zero, U.src_mor]
      have h₃ : C.tgt (U.mor L.o) = C.src (U.mor b) := by rw [U.tgt_mor, U.src_mor, ho]
      have h₄ : C.tgt (U.mor L.p) = C.src (U.mor a) := by rw [U.tgt_mor, U.src_mor, hp]
      rw [C.comp_congr (U.mor_comp _ _ hp) rfl, C.assoc _ _ _ h₄ k, C.comp_congr rfl e₁,
        ← C.assoc _ _ _ h₁ k', C.comp_congr (L.link h₁ h₂) rfl, C.assoc _ _ _ h₂ h₃]
      exact C.comp_congr rfl (U.mor_comp _ _ ho).symm _ }

/-- Binding data of an arrow preceded by a path of the near point. -/
noncomputable def moveLeft {E₀ E : WeakCalculus.{u}} {V : E₀.Hom E} {e : E.Mor 0} {X Z : E₀.Ob 0}
    (L : BindingData V.toHom e X Z) {u : E₀.Mor 0} (hu : E₀.IsPath u) (ut : E₀.tgt u = X)
    (hs : E.src e = V.ob X) (ht : E.tgt e = V.ob Z) (h : E.tgt (V.mor u) = E.src e) :
    BindingData V.toHom (E.comp (V.mor u) e h) (E₀.tgt (E₀.symmPath hu))
      (E₀.tgt (E₀.one Z)) :=
  L.move (E₀.symmPath hu) (E₀.one Z) ((WeakCalculus.src_symmPath hu).trans ut) (E₀.src_one Z) hs (by
    have k : E.tgt (V.mor (E₀.symmPath hu)) = E.src (V.mor u) := by
      rw [V.tgt_mor, V.src_mor, WeakCalculus.tgt_symmPath]
    have e₁ : E.comp (V.mor (E₀.symmPath hu)) (V.mor u) k = E.one (V.ob X) := by
      rw [← V.mor_comp _ _ (WeakCalculus.tgt_symmPath hu), WeakCalculus.symmPath_comp, V.mor_one,
        ut]
    refine ⟨k.trans (E.src_comp _ _ _).symm, by rw [ht, V.src_mor, E₀.src_one], ?_⟩
    rw [← E.assoc _ _ _ k h, E.comp_congr e₁ rfl, E.one_comp', E.comp_congr rfl (V.mor_one Z),
      E.comp_one'])

/-- Binding data of an arrow followed by a path of the far point. -/
def moveRight {E₀ E : WeakCalculus.{u}} {V : E₀.Hom E} {e : E.Mor 0} {X Z : E₀.Ob 0}
    (L : BindingData V.toHom e X Z) {u : E₀.Mor 0} (us : E₀.src u = Z)
    (hs : E.src e = V.ob X) (h : E.tgt e = E.src (V.mor u)) :
    BindingData V.toHom (E.comp e (V.mor u) h) (E₀.tgt (E₀.one X)) (E₀.tgt u) :=
  L.move (E₀.one X) u (E₀.src_one X) us hs
    ⟨by rw [V.tgt_mor, E₀.tgt_one, E.src_comp, hs], h, by
      rw [E.comp_congr (V.mor_one X) rfl, E.one_comp']⟩

end BindingData

end HigherCat.PointedMorita
