/-
CoCartesian sections under a pointed finite set through a given object.
-/
import Canon.Bridge.Proofs.InfinityCat.Powers.Restrictions
import Canon.Bridge.Proofs.InfinityCat.Powers.Fibrations
import Canon.Lemmas.InfinityCat.NerveZero
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# The powers contain every coCartesian arrow

With no tensor products a vertex of the `k`-th power of `q` is a family of objects indexed by the
pointed sets under `⟨k⟩`, related by coCartesian edges.  There is one through every object over
`⟨k⟩`, so every arrow out of `⟨k⟩` has a coCartesian edge with given source among its values.

## Main results

* `HigherCat.Bridge.exists_power_edge`
* `HigherCat.Bridge.isDeltaMonoidal_zero_of_isCoCartesianFibration`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Prod

namespace InfinityCat

/-- Smashing with `⟨1⟩` on the right changes no pointed map. -/
theorem FinPtd.smash_map_one_right {a b : FinPtd.{u}} (f : a ⟶ b) :
    FinPtd.smash.map ((f ×ₘ 𝟙 (FinPtd.of.{u} 1)) : (a, FinPtd.of.{u} 1) ⟶ (b, FinPtd.of.{u} 1)) =
      eqToHom (show FinPtd.smash.obj (a, FinPtd.of.{u} 1) = a from ULift.ext _ _ (mul_one a.card)) ≫
        f ≫ eqToHom (show b = FinPtd.smash.obj (b, FinPtd.of.{u} 1) from
          (ULift.ext _ _ (mul_one b.card)).symm) := by
  funext i
  have hi : (finProdFinEquiv.symm i).1 = Fin.cast (mul_one a.card) i :=
    Fin.ext (Nat.div_one (i : ℕ))
  refine Eq.trans ?_ ((congrArg (Option.bind · _) (FinPtd.eqToHom_apply _ i)).trans
    (Option.bind_some _ _)).symm
  change ((f (finProdFinEquiv.symm i).1).bind fun x =>
      (some (finProdFinEquiv.symm i).2).map fun y => finProdFinEquiv (x, y)) =
    (f (Fin.cast (mul_one a.card) i)).bind _
  rw [hi]
  cases f (Fin.cast (mul_one a.card) i) with
  | none => rfl
  | some y =>
    refine Eq.trans (Option.bind_some _ _) (Eq.trans ?_ (Option.bind_some _ _).symm)
    refine Eq.trans ?_ (FinPtd.eqToHom_apply _ _).symm
    exact congrArg some (Fin.ext (by simp [finProdFinEquiv]; exact one_mul _))

end InfinityCat

namespace HigherCat.Bridge

open InfinityCat

/-- With no tensor products a coCartesian fibration is monoidal: every fibre is everything. -/
theorem isDeltaMonoidal_zero_of_isCoCartesianFibration {C : SSet.{u}} {p : C ⟶ NDelta.{u} 0}
    (hp : IsCoCartesianFibration p) : IsDeltaMonoidal 0 p where
  isCoCartesianFibration := hp
  segal I := by
    have := hp.1
    have hle : ∀ s t : (NDelta.{u} 0) _⦋0⦌, fibre p s ≤ fibre p t := fun s t => by
      rw [fibre_zero_eq_top, fibre_zero_eq_top]
    refine ⟨fun _ => Subcomplex.homOfLE (hle _ _), fun c => ⟨fst _ _ ≫ (fibre p _).ι,
      ⟨NDelta.hom_zero_ext _ _ _, fun k => ?_⟩, ι₀_fst_assoc _ _, ?_⟩, ?_⟩
    · rw [lift_fst_assoc, const_comp]
      exact (const_app_edge k.1 (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm ▸
        isCoCartesianEdge_σ_zero hp.1 k.1
    · rw [ι₁_fst_assoc, Subcomplex.homOfLE_ι]
    · let c₀ : DeltaN.Cell I := fun k => k.elim0
      have hc : ∀ c : DeltaN.Cell I, c = c₀ := fun c => funext fun k => k.elim0
      have : IsIso (Pi.lift fun _ : DeltaN.Cell I =>
          (Subcomplex.homOfLE (hle (NDelta.pt I) (NDelta.corolla 0)))) :=
        ⟨⟨Pi.π (fun _ : DeltaN.Cell I => (fibre p (NDelta.corolla 0) : SSet.{u})) c₀ ≫
            Subcomplex.homOfLE (hle _ _), by
          rw [← Category.assoc, Pi.lift_π]
          rfl, Pi.hom_ext _ _ fun c => by
          rw [Category.assoc, Category.assoc, Pi.lift_π, Category.id_comp, hc c]
          exact Category.comp_id _⟩⟩
      have : Quasicategory (fibre p (NDelta.pt I) : SSet.{u}) := quasicategory_fibre p _
      exact isEquivalence_of_isIso _

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The base of the powers with no tensor products, at the only object, forgets. -/
theorem lift_id_const_gammaBase_zero (k : SegalGamma) :
    lift (𝟙 (gammaUnder.{u}.obj (op k)))
        (SSet.const (NDelta.pt.{u} fun i : Fin 0 => i.elim0)) ≫ gammaBase.{u} 0 k =
      nerveMap (Under.forget (FinPtd.ofGamma.{u}.obj k)) := by
  have hF : Functor.prod' (𝟭 (Under (FinPtd.ofGamma.{u}.obj k)))
      ((Functor.const _).obj (op (DeltaN.of.{u} fun i : Fin 0 => i.elim0))) ⋙
      (Under.forget (FinPtd.ofGamma.{u}.obj k)).prod (DeltaN.cut.{u} 0) ⋙ FinPtd.smash =
        Under.forget (FinPtd.ofGamma.{u}.obj k) :=
    CategoryTheory.Functor.ext (fun X => ULift.ext _ _ (mul_one X.right.card)) fun X Y f => by
      refine Eq.trans ?_ (FinPtd.smash_map_one_right f.right)
      exact congrArg (fun g => FinPtd.smash.map (f.right ×ₘ g))
        ((DeltaN.cut.{u} 0).map_id (op (DeltaN.of.{u} fun i : Fin 0 => i.elim0)))
  refine Eq.trans ?_ (congrArg (fun F => nerveMap F) hF)
  ext Δ σ
  rfl

/-- Every arrow out of a pointed set has a coCartesian edge with given source among the values of
a vertex of the power with no tensor products. -/
theorem exists_power_edge (hq : IsCoCartesianFibration q) (a : V _⦋0⦌)
    (f : NFin.{u} _⦋1⦌) (hf : NFin.{u}.δ 1 f = q.app _ a) :
    ∃ (k : SegalGamma) (x : (deltaPower q 0 k : SSet.{u}) _⦋0⦌)
      (e : (gammaUnder.{u}.obj (op k)) _⦋1⦌),
      V.δ 1 (((homVertexEquiv _ V).symm x.1.1).app _ e) = a ∧
        q.app _ (((homVertexEquiv _ V).symm x.1.1).app _ e) = f := by
  let c : ComposableArrows FinPtd.{u} 1 := f
  let k : SegalGamma := (c.left.card : ℕ)
  let P := Under (FinPtd.ofGamma.{u}.obj k)
  let Z : SSet.{u} := NDelta.{u} 0
  let pt : Z _⦋0⦌ := NDelta.pt.{u} fun i : Fin 0 => i.elim0
  let base : nerve P ⊗ Δ[0] ⟶ NFin.{u} := nerve P ◁ SSet.const pt ≫ gammaBase.{u} 0 k
  have hbase : ∀ (m : ℕ) (y : (nerve P) _⦋m⦌) (z : (Δ[0] : SSet.{u}) _⦋m⦌),
      base.app _ (y, z) = (nerveMap (Under.forget (FinPtd.ofGamma.{u}.obj k))).app _ y :=
    fun m y z => congrArg (fun φ : gammaUnder.{u}.obj (op k) ⟶ NFin.{u} => φ.app _ y)
      (lift_id_const_gammaBase_zero k)
  let x₀ : P := Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k))
  have hv : SSet.const a ≫ q =
      lift (SSet.const (nerveEquiv.symm x₀)) (𝟙 Δ[0]) ≫ base := by
    rw [const_comp]
    refine SSet.yonedaEquiv.injective ?_
    refine (yonedaEquiv_const _).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
    refine Eq.trans (hf.symm.trans ?_) (hbase 0 _ _).symm
    exact ComposableArrows.ext₀ rfl
  let u₀ : nerve P ⊗ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ V :=
    { app := fun _ => ↾fun z => (z.2.2 : False).elim
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun z => (z.2.2 : False).elim }
  obtain ⟨w, hwq, -, hw₀, hwe⟩ := hq.exists_family_extension (Under.mkIdInitial (X :=
    FinPtd.ofGamma.{u}.obj k)) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι base u₀ (SSet.const a)
    (by ext d z; exact (z.2.2 : False).elim) hv
    (by ext d z; exact (z.2 : False).elim) (fun _ z => (z.2 : False).elim)
  obtain ⟨h, hh, -⟩ := exists_hom_coCartesianSections (q := q) (g := gammaBase.{u} 0 k) w
    (SSet.const pt) hwq hwe
  let t : Δ[0] ⟶ (ihom (gammaUnder.{u}.obj (op k))).obj V :=
    h ≫ (coCartesianSections q (gammaBase.{u} 0 k)).ι ≫ fst _ _
  let z₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  let γ : x₀ ⟶ (Under.mk (c.hom : FinPtd.ofGamma.{u}.obj k ⟶ c.right) : P) :=
    Under.homMk c.hom (Category.id_comp _)
  let e : (gammaUnder.{u}.obj (op k)) _⦋1⦌ := (nerve.edgeMk (C := P) γ).edge
  refine ⟨k, h.app _ z₀, e, ?_, ?_⟩
  all_goals
    have hval : ((homVertexEquiv _ V).symm (h.app _ z₀).1.1).app _ e =
        w.app _ (e, (Δ[0] : SSet.{u}).σ 0 z₀) := by
      refine (congrArg (fun φ : gammaUnder.{u}.obj (op k) ⟶ V => φ.app _ e)
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry t z₀)).trans ?_
      refine Eq.trans ?_ (congrArg (fun φ : nerve P ⊗ Δ[0] ⟶ V => φ.app _ _) hh)
      exact congrArg (fun y => (MonoidalClosed.uncurry t).app _ y) (lift_id_const_app_one z₀ e)
  · refine (congrArg (fun y => V.δ 1 y) hval).trans ?_
    refine (δ_naturality_apply w 1 _).symm.trans ?_
    refine Eq.trans ?_ ((congrArg (fun φ : Δ[0] ⟶ V => φ.app _ z₀) hw₀).trans
      (const_app_zero a z₀))
    refine congrArg (fun y => w.app _ y)
      (Prod.ext ?_ (stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))))
    refine (nerve.edgeMk (C := P) γ).src_eq.trans (Eq.symm ?_)
    exact const_app_zero (Y := nerve P) (nerveEquiv.symm x₀) z₀
  · refine (congrArg (fun y => q.app _ y) hval).trans ?_
    refine (congrArg (fun φ : nerve P ⊗ Δ[0] ⟶ NFin.{u} => φ.app _ _) hwq).trans
      ((hbase 1 _ _).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end HigherCat.Bridge
