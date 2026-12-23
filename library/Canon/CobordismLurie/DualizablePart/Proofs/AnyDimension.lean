import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse
import Canon.HigherCat.Duals.Witnesses.PicardConverse
import Canon.HigherCat.InvertibleTheories
import Canon.Lemmas.HigherCat.CoherentComponentInclusion
import Canon.Models.StatementNotions.FreeOnFullyDualizable.InvertiblePart

/-!
# The universal part with duals in any dimension and universe

Every symmetric monoidal `(∞, n)`-category has a universal part with duals, whose objects are the
fully dualizable ones. In dimension zero these are the invertible objects: a functor out of a
symmetric monoidal `∞`-groupoid in which all objects are invertible has invertible values.

## Main results

* `CobordismLurie.DualizablePart.exists_universalPart_zero`
* `CobordismLurie.DualizablePart.exists_universalPart`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace CobordismLurie.DualizablePart

section Zero

variable {B C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0}

/-- A levelwise weak equivalence of symmetric monoidal `∞`-groupoids reflects invertible
objects. -/
theorem isInvertibleObj_of_isWeakEquivalence {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0}
    {r : C ⟶ T} (hr : ∀ m K, IsWeakEquivalence ((r.app m).app K)) {x : (C.obj (1 : ℕ)).Obj}
    (h : IsInvertibleObj T (objMap (r.app (1 : ℕ)) x)) : IsInvertibleObj C x := by
  have hs (m : SegalGamma) (t : (T.obj m).Obj) :
      ∃ c : (C.obj m).Obj, SSet.π₀.mk (objMap (r.app m) c) = SSet.π₀.mk t := by
    obtain ⟨c, hc⟩ := (hr m (op (zeroIndex 0))).bijective_mapπ₀.2 (SSet.π₀.mk t)
    obtain ⟨c, rfl⟩ := c.mk_surjective
    exact ⟨c, (SSet.mapπ₀_mk _ _).symm.trans hc⟩
  have hi {a b : (C.obj (1 : ℕ)).Obj} (e : SSet.π₀.mk (objMap (r.app (1 : ℕ)) a) =
      SSet.π₀.mk (objMap (r.app (1 : ℕ)) b)) : SSet.π₀.mk a = SSet.π₀.mk b :=
    (hr (1 : ℕ) (op (zeroIndex 0))).bijective_mapπ₀.1
      ((SSet.mapπ₀_mk _ _).trans (e.trans (SSet.mapπ₀_mk _ _).symm))
  have hn {m : SegalGamma} (f : m ⟶ (1 : ℕ)) {c : (C.obj m).Obj} {t : (T.obj m).Obj}
      (e : SSet.π₀.mk (objMap (r.app m) c) = SSet.π₀.mk t) :
      SSet.π₀.mk (objMap (r.app (1 : ℕ)) (objMap (C.map f) c)) =
        SSet.π₀.mk (objMap (T.map f) t) := by
    refine (congrArg (fun g => SSet.π₀.mk (objMap g c)) (r.naturality f)).trans ?_
    exact (SSet.mapπ₀_mk _ _).symm.trans
      ((congrArg (SSet.mapπ₀ ((T.map f).app (op (zeroIndex 0)))) e).trans (SSet.mapπ₀_mk _ _))
  obtain ⟨-, p, e, h₀, -, h₂⟩ := h
  obtain ⟨p', hp⟩ := hs _ p
  obtain ⟨e', he⟩ := hs _ e
  exact ⟨_, p', e', hi ((hn _ hp).trans h₀), rfl, hi ((hn _ hp).trans (h₂.trans (hn _ he).symm))⟩

/-- The universal part with duals of a symmetric monoidal `∞`-groupoid: its invertible objects. -/
theorem exists_universalPart_zero (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0) (i : Cfd ⟶ C),
      IsSymmetricMonoidalComplete Cfd ∧ HasDuals Cfd ∧
      (∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{u} 0, HasDuals D →
        IsWeakEquivalence ((funPostcomp D i).app (op (zeroIndex 0)))) ∧
      ∀ x : (C.obj (1 : ℕ)).Obj, IsFullyDualizable C x →
        x ∈ Set.range (((i.app (1 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌)) := by
  have kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K) := fun m K => (hC.2 m).2.1 K.unop
  obtain ⟨E, i, hE, hd, hi, hr⟩ := exists_invertiblePart hC.1 kC
  have kE : ∀ m K, SSet.KanComplex ((E.obj m).obj K) := fun m K =>
    have := kC m K
    (hi m K).kanComplex
  refine ⟨E, i, ⟨hE, fun m => ⟨hE.1 m, fun k => kE m (op k), fun j => j.elim0⟩⟩, hd,
    fun D hD => ?_, fun x hx => ?_⟩
  · refine @isWeakEquivalence_of_isIso _ _ _
      (coherentNat.isIso_postcomp_of_isComponentInclusion (F := funSource D)
        (β := Functor.uncurry.map i) (fun d => hi d.1 d.2) ?_)
    rintro Z ⟨m, K⟩ ⟨b, ⟨c⟩⟩
    obtain rfl : K = op (zeroIndex 0) := congrArg op (Subsingleton.elim K.unop (zeroIndex 0))
    obtain ⟨f, rfl⟩ := Quot.mk_surjective c
    obtain rfl : f = toZero _ := hom_zeroIndex_ext _ _
    let r := symmMonoidalFun.resolutionUnit C
    let S : D ⟶ symmMonoidalFun.resolution C := symmMonoidalFun.strictify Z
    refine hr m _ fun β => isInvertibleObj_of_isWeakEquivalence (r := r)
      (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app C) ?_
    obtain ⟨y, p, e, h₀, h₁, h₂⟩ := (isInvertibleObj_of_hasDuals D hD
      (objMap (D.map (SegalGamma.segalMorphism m β)) b)).map S
    refine ⟨y, p, e, Eq.trans h₀ ?_, h₁, h₂⟩
    let g := SegalGamma.segalMorphism m β
    let v := (coherentHom.evalAt (F := Functor.uncurry.obj D) (G := Functor.uncurry.obj C)
      (CategoryTheory.Prod.snd _ _) (m, op (zeroIndex 0)) b).app (op ⦋0⦌) Z
    refine (congrArg (fun φ => SSet.π₀.mk (objMap φ b)) (S.naturality g)).trans (Eq.trans ?_
      (congrArg (fun φ => SSet.π₀.mk (objMap φ v)) (r.naturality g)).symm)
    exact (SSet.mapπ₀_mk _ _).symm.trans ((congrArg
      (SSet.mapπ₀ (((symmMonoidalFun.resolution C).map g).app (op (zeroIndex 0))))
        (symmMonoidalFun.π₀_mk_strictify Z m _ b)).trans (SSet.mapπ₀_mk _ _))
  · obtain ⟨D, F, d, -, hD, e⟩ := hx
    obtain ⟨y, p, e', h₀, h₁, h₂⟩ := (isInvertibleObj_of_hasDuals D hD d).map F
    refine hr 1 x fun β => ?_
    rw [show SegalGamma.segalMorphism 1 β = 𝟙 _ from SegalGamma.hom_ext (by decide +revert),
      C.map_id]
    exact ⟨y, p, e', Eq.trans h₀ e, h₁, h₂⟩

end Zero

/-- **The universal part with duals in any dimension and universe.** All fully dualizable objects
lie in it. -/
theorem exists_universalPart {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) :
    ∃ (Cfd : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : Cfd ⟶ C),
      IsSymmetricMonoidalComplete Cfd ∧ HasDuals Cfd ∧
      (∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n, IsSymmetricMonoidalComplete D → HasDuals D →
        IsWeakEquivalence ((funPostcomp D i).app (op (zeroIndex n)))) ∧
      ∀ x : (C.obj (1 : ℕ)).Obj, IsFullyDualizable C x →
        x ∈ Set.range (((i.app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)) := by
  obtain _ | n := n
  · obtain ⟨E, i, hE, hd, h, hx⟩ := exists_universalPart_zero hC
    exact ⟨E, i, hE, hd, fun D _ => h D, hx⟩
  obtain ⟨E, i, hE, hd, h, hi⟩ := exists_universalPart_any_universe _ n.succ_pos C hC
  refine ⟨E, i, hE, hd, h, fun x ⟨B₀, F₀, b₀, hB₀, hd₀, e₀⟩ => ?_⟩
  obtain ⟨B, F, hB, -, hBd, hb⟩ :=
    CobordismGeneral.DualPart.exists_complete_hasDualCells_over hC hB₀ hd₀ F₀
  obtain ⟨b, hb⟩ := hb (1 : ℕ) (op (zeroIndex (n + 1))) b₀
  exact (CobordismLow.DualLink.IsComponentInclusion.mem_range_of_π₀_eq ⟨(hi _ _).1, (hi _ _).2⟩
    (hb.trans ((isEquivalentObj_iff_of_isCompleteNFoldSegal (hC.2 _) _ _).1 e₀))).1
      (mem_range_part_of_map hi (h B hB hBd) F ((1 : ℕ), op (zeroIndex (n + 1))) b)

end CobordismLurie.DualizablePart
