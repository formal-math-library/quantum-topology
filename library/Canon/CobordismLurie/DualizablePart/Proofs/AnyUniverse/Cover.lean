import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FdPieces
import Canon.CobordismLurie.DualizablePart.Proofs
import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse.Part
import Canon.CobordismLurie.DualizablePart.Proofs.AnyUniverse.Universality

/-!
# Countable diagrams over the part with duals of a large target

A countable diagram over the part with duals meets countably many witnesses. These lie, with the
paths to their values, in one small piece of the target; in the small model of that piece they
lie in the part with duals. So the diagram factors through the lift of a small category with duals.

## Main results

* `CobordismLurie.DualizablePart.mem_range_part_of_map`
* `CobordismLurie.DualizablePart.exists_cover_dualPart`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  CobordismLurie.AnyUniverse
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace CobordismLurie.DualizablePart

variable {n : ℕ}

/-- A part through which all functors out of `B` factor up to homotopy contains the images of all
maps from `B`. -/
theorem mem_range_part_of_map {B Q Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {i : Q ⟶ Z}
    (hi : ∀ m K, IsPathComponentInclusion ((i.app m).app K))
    (hw : IsWeakEquivalence ((funPostcomp B i).app (op (zeroIndex n)))) (f : B ⟶ Z)
    (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((Functor.uncurry.obj B).obj d) _⦋0⦌) :
    ((Functor.uncurry.map f).app d).app (op ⦋0⦌) p ∈
      Set.range (((Functor.uncurry.map i).app d).app (op ⦋0⦌)) := by
  have h := value_mem_range_of_isWeakEquivalence hi hw (symmMonoidalFun.ofNatTrans f) d
    ⟨p, ULift.up (Quot.mk _ (toZero d.2.unop))⟩
  exact Eq.mp (congrArg (· ∈ _)
    (coherentNat.evalAt_ofNatTrans (fst _ _ ≫ Functor.uncurry.map f) d _)) h

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A map of `Γ`-objects whose values lie in a subdiagram lands in it. -/
theorem exists_lift_curried (Y : SubDiagram (Functor.uncurry.obj C))
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (f : A ⟶ C)
    (h : ∀ d l x, ((Functor.uncurry.map f).app d).app l x ∈ Y.obj (d, l)) :
    ∃ g : A ⟶ Y.curried, g ≫ Y.curriedIncl = f := by
  obtain ⟨g, hg⟩ := Y.exists_lift (Functor.uncurry.map f) h
  refine ⟨(Functor.currying.unitIso.app A).hom ≫ Functor.curry.map g, ?_⟩
  exact NatTrans.ext (funext fun m => NatTrans.ext (funext fun K =>
    congrArg (fun t => t.app (m, K)) hg))

/-- **Countable diagrams over the part with duals factor through lifts of small categories with
duals.** -/
theorem exists_cover_dualPart (hn : 1 ≤ n) (hC : IsSymmetricMonoidalComplete C)
    (W : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
    (f : W ⟶ Functor.uncurry.obj (dualPartGamma C)) (hW : IsCountableDiagram W) :
    ∃ (U : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (h : U ⟶ dualPartGamma C)
      (g : W ⟶ Functor.uncurry.obj U),
      (IsSymmetricMonoidalComplete U ∧ HasDuals U) ∧ g ≫ Functor.uncurry.map h = f := by
  let f' : W ⟶ Functor.uncurry.obj C := f ≫ Functor.uncurry.map (dualPartIncl C)
  let ι := Σ d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ, (W.obj d) _⦋0⦌
  have : ∀ d, Countable ((W.obj d) _⦋0⦌) := fun d => hW d _
  have hval : ∀ w : ι, IsDualValue C w.1 ((f'.app w.1).app (op ⦋0⦌) w.2) := fun w =>
    (mem_dualPart_zero_iff C w.1 _).1 ((f.app w.1).app (op ⦋0⦌) w.2).2
  choose P h hP hPd p hp using hval
  have he : ∀ w : ι, Nonempty (SSet.Edge
      (((Functor.uncurry.map (h w)).app w.1).app (op ⦋0⦌) (p w))
      ((f'.app w.1).app (op ⦋0⦌) w.2)) := fun w =>
    haveI : SSet.KanComplex ((Functor.uncurry.obj C).obj w.1) := (hC.2 w.1.1).2.1 w.1.2.unop
    nonempty_edge_of_π₀_mk_eq _ (hp w)
  obtain ⟨Te, hTe, heTe⟩ := exists_small_subDiagram_mem (X := Functor.uncurry.obj C)
    (fun w : ι => (w.1, op ⦋1⦌)) fun w => (he w).some.edge
  let T : SubDiagram (Functor.uncurry.obj C) :=
    SubDiagram.range f' ⊔ ((⨆ w : ι, SubDiagram.range (Functor.uncurry.map (h w))) ⊔ Te)
  have hT : T.IsSmall := (isSmall_range f' fun K m => have := hW K m; inferInstance).sup
    ((isSmall_iSup fun w => isSmall_range _ (isSmallDiagram_liftGamma (P w))).sup hTe)
  obtain ⟨Y, Z, e, hTY, -, hZ, -⟩ := exists_small_piece hC T hT
  obtain ⟨Q, i, hQ, hQd, huniv, hi, -⟩ := exists_universal_part_with_duals_proved n hn Z hZ
  have memY : ∀ c (s : (total (Functor.uncurry.obj C)).obj c), s ∈ T.obj c → s ∈ Y.obj c :=
    fun c s hs => hTY c hs
  obtain ⟨g₁, hg₁⟩ := Y.exists_lift f' fun d l x => memY (d, l) _ (by
    rw [Subfunctor.max_obj]
    exact Or.inl ⟨x, rfl⟩)
  let f₁ : W ⟶ Functor.uncurry.obj (liftGamma.{u} Z) :=
    g₁ ≫ Y.uncurryCurriedIso.inv ≫ Functor.uncurry.map e.inv
  let j : liftGamma.{u} Q ⟶ liftGamma.{u} Z := Functor.whiskerRight i _
  have hj : ∀ d, IsComponentInclusion ((Functor.uncurry.map j).app d) := fun d =>
    isComponentInclusion_uliftFunctor_map ⟨(hi d.1 d.2).1, (hi d.1 d.2).2⟩
  have hvert : ∀ d (x : (W.obj d) _⦋0⦌), (f₁.app d).app (op ⦋0⦌) x ∈
      Set.range (((Functor.uncurry.map j).app d).app (op ⦋0⦌)) := fun d x => by
    let w : ι := ⟨d, x⟩
    obtain ⟨g, hg⟩ := exists_lift_curried Y (h w) fun d' l y => memY (d', l) _ (by
      rw [Subfunctor.max_obj, Subfunctor.max_obj, Subfunctor.iSup_obj]
      exact Or.inr (Or.inl (Set.mem_iUnion.2 ⟨w, y, rfl⟩)))
    let φ : P w ⟶ Z := liftGammaFullyFaithful.{u}.preimage (g ≫ e.inv)
    have hφ : Functor.whiskerRight φ _ = g ≫ e.inv :=
      liftGammaFullyFaithful.{u}.map_preimage (g ≫ e.inv)
    obtain ⟨q, hq⟩ := mem_range_part_of_map hi (huniv (P w) (hP w) (hPd w)) φ d (p w).down
    have hmem : ((Functor.uncurry.map (g ≫ e.inv)).app d).app (op ⦋0⦌) (p w) ∈
        Set.range (((Functor.uncurry.map j).app d).app (op ⦋0⦌)) := by
      rw [← hφ]
      exact ⟨(ULift.up q : ULift.{u, 0} _), congrArg ULift.up hq⟩
    let ed : ((Y.curried.obj d.1).obj d.2) _⦋1⦌ := ⟨(he w).some.edge, memY (d, op ⦋1⦌) _ (by
      rw [Subfunctor.max_obj, Subfunctor.max_obj]
      exact Or.inr (Or.inr (heTe w)))⟩
    have hinj := Y.curriedIncl_injective d.1 d.2 (op ⦋0⦌)
    let E : SSet.Edge (X := (Y.curried.obj d.1).obj d.2) (((g.app d.1).app d.2).app (op ⦋0⦌) (p w))
        ((g₁.app d).app (op ⦋0⦌) x) :=
      { edge := ed
        src_eq := hinj ((NatTrans.naturality_apply ((Y.curriedIncl.app d.1).app d.2) _ ed).trans
          ((he w).some.src_eq.trans
            (congrArg (fun t => ((t.app d.1).app d.2).app (op ⦋0⦌) (p w)) hg).symm))
        tgt_eq := hinj ((NatTrans.naturality_apply ((Y.curriedIncl.app d.1).app d.2) _ ed).trans
          ((he w).some.tgt_eq.trans
            (congrArg (fun t => (t.app d).app (op ⦋0⦌) x) hg₁).symm)) }
    exact ((hj d).mem_range_of_π₀_eq
      (SSet.π₀.sound (E.map ((e.inv.app d.1).app d.2)))).1 hmem
  choose k hk using fun d => (hj d).exists_lift (f₁.app d) (hvert d)
  let g : W ⟶ Functor.uncurry.obj (liftGamma.{u} Q) :=
    { app := k
      naturality := fun d d' φ => by
        have := (hj d').mono
        rw [← cancel_mono ((Functor.uncurry.map j).app d'), Category.assoc, Category.assoc, hk,
          (Functor.uncurry.map j).naturality φ, reassoc_of% hk d, f₁.naturality] }
  obtain ⟨h', hh'⟩ := exists_lift_dualPart C hQ hQd (j ≫ e.hom ≫ Y.curriedIncl)
  refine ⟨liftGamma.{u} Q, h', g, ⟨isSymmetricMonoidalComplete_liftGamma_iff.2 hQ,
    hasDuals_liftGamma_iff.2 hQd⟩, ?_⟩
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _
    fun x => (dualPart C).curriedIncl_injective d.1 d.2 l ?_)
  refine (congrArg (fun t => ((t.app d.1).app d.2).app l ((k d).app l x)) hh').trans ?_
  refine (congrArg (((e.hom ≫ Y.curriedIncl).app d.1).app d.2 |>.app l)
    (congrArg (fun t => t.app l x) (hk d))).trans ?_
  refine (congrArg (fun t => (((t ≫ Y.curriedIncl).app d.1).app d.2).app l ((g₁.app d).app l x))
    e.inv_hom_id).trans ?_
  exact congrArg (fun t => (t.app d).app l x) hg₁

end CobordismLurie.DualizablePart
