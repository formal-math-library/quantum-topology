import Canon.Bridge.Proofs.InfinityCat.SelfModule.Basic
import Canon.Lemmas.InfinityCat.LeftModuleFamily.UnderlyingComparison
import Canon.Lemmas.InfinityCat.ModuleUnit.PairLifts
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Action

/-!
# The pairing of a free module and an object is free

If a left module `N` in `q` is free on an object `c` then the value `P (N, m)` of a pairing is
free on the action `c ⊗ m`: the witness of `N` is paired with the object `m`, and the action and
the natural equivalence to the values of the pairing carry it over (Lurie, *Higher algebra*,
Theorem 4.8.4.6).

## Main results

* `InfinityCat.pairingPairs.IsTensor.isFreeArrow_zeroValue`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.LocalizationExistence (pairEdge)

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}

open leftModuleFamily (zeroValue)

/-- **The pairing of a free module and an object is free.** -/
theorem pairingPairs.IsTensor.isFreeArrow_zeroValue [Quasicategory M]
    (h : IsCommutativeModule q s r)
    (hV : IsCommutativeModule q (selfModule.toBase q) (selfModule.toAlgebra q))
    {P : pairingPairs q s r A ⟶ leftModuleFamily q s r A} (hP : pairingPairs.IsTensor h P)
    {act : selfDomain q s r ⟶ M} (ha : IsSelfAction h act)
    {Z : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ selfDomain q s r}
    {H : (NDelta.{u} 1 ⊗ pairingPairs q s r A) ⊗ Δ[1] ⟶ M}
    (hZ : Z ≫ selfDomain.toBase q s r = pairingPairs.stepSets q s r A)
    (hZ₁ : Z ≫ selfDomain.fstVar q s r = (NDelta.{u} 1 ◁ pairingPairs.module q s r A) ≫
      algebraModules.evaluation q A ≫ fst _ _)
    (hH₀ : ι₀ ≫ H = Z ≫ selfDomain.sndVar q s r)
    (hH₁ : ι₁ ≫ H = snd _ _ ≫ pairingPairs.object q s r A)
    (hHs : H ≫ s = lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry
      ((NDelta.{u} 1 ◁ pairingPairs.set q s r A) ≫ nervePairArrow MarkedFin.forgetStepsRight))
    (hHc : ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H)))
    {Θ : (NDelta.{u} 1 ⊗ pairingPairs q s r A) ⊗ Δ[1] ⟶ M} (hΘ₀ : ι₀ ≫ Θ = Z ≫ act)
    (hΘ₁ : ι₁ ≫ Θ = (NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _)
    (hΘ : Θ ≫ h.toAlgebraOver = fst _ _ ≫ Z ≫ act ≫ h.toAlgebraOver)
    (hΘi : IsInvertibleTransformation Θ)
    (p : (pairingPairs q s r A : SSet.{u}) _⦋0⦌)
    (hp : (pairingPairs.set q s r A).app _ p = NMarked.pt 0)
    {N : (fibre (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (NMarked.pt 0) : SSet.{u}) _⦋0⦌} (hN : N.1 = (pairingPairs.module q s r A).app _ p)
    {y : (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋0⦌}
    (hy : y.1 = P.app _ p)
    {z : (selfDomain q s r) _⦋0⦌} (e : Edge z (Z.app _ (atOrdinal _ 0 p)))
    (hes : (selfDomain.toBase q s r).app _ e.edge =
      (NMarked (Fin 2)).σ 0 ((pairingPairs.set q s r A).app _ p))
    (hsnd : IsInvertibleEdge (e.map (selfDomain.sndVar q s r)))
    {x₁ : (commutativeModuleRestriction (selfModule.toBase q)) _⦋0⦌}
    (e₁ : Edge x₁ ((zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q) A).app _
      (atOrdinal _ 0 N)))
    (he₁ : (restrictionFst (selfModule.toBase q)).app _ e₁.edge =
      (selfDomain.fstVar q s r).app _ e.edge)
    (hfree : IsFreeArrow (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q (selfModule.toBase q) (selfModule.toAlgebra q)
        hV.comp_eq) (zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q) A) N e₁)
    {x : (commutativeModuleRestriction s) _⦋0⦌}
    (e' : Edge x ((zeroValue q s r A).app _ (atOrdinal _ 0 y)))
    (he's : (pullback.snd s NMarked.cut.{u}).app _ e'.edge =
      (NDelta.{u} 1).σ 0 (NDelta.pt fun _ => ⦋0⦌))
    (ec : Edge (act.app _ z) (((NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫
      fst _ _).app _ (atOrdinal _ 0 p)))
    (hec : HomotopyCategory.homMk (e.map act).toTruncated ≫ HomotopyCategory.homMk
      (component Θ hΘ₀ hΘ₁ (atOrdinal _ 0 p)).toTruncated =
        HomotopyCategory.homMk ec.toTruncated)
    (he' : (restrictionFst s).app _ e'.edge = ec.edge) :
    IsFreeArrow (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) (zeroValue q s r A) y e' := by
  have hs := h.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} (Fin 2)) := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration (selfModule.toBase q) := hV.isCoCartesianFibration.1
  have : Quasicategory (selfModule q) := quasicategory_of_innerFibration (selfModule.toBase q)
  have := (selfDomain.isCoCartesianFibration h).1
  have : Quasicategory (selfDomain q s r) :=
    quasicategory_of_innerFibration (selfDomain.toBase q s r)
  have hPs := hP.1.1
  let v' : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ M :=
    (NDelta.{u} 1 ◁ P) ≫ leftModuleFamily.evaluation q s r A ≫ fst _ _
  -- the values seen on the pairs
  have hvM : ∀ {n : ℕ} (a : (NDelta.{u} 1) _⦋n⦌)
      (u : (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u}) _⦋n⦌)
      (w : (pairingPairs q s r A : SSet.{u}) _⦋n⦌), u.1 = P.app _ w →
      (restrictionFst s).app _ ((zeroValue q s r A).app _ (a, u)) = v'.app _ (a, w) :=
    fun a u w hu => (congrArg (fun k : NDelta.{u} 1 ⊗
        (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u}) ⟶ M => k.app _ (a, u))
      (pullback.lift_fst _ _ _ : zeroValue q s r A ≫ restrictionFst s = _)).trans
      (congrArg (fun b => (leftModuleFamily.value q s r A).app _ (a, b)) hu)
  have hvS : ∀ {n : ℕ} (a : (NDelta.{u} 1) _⦋n⦌)
      (u : (fibre (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
        (NMarked.pt 0) : SSet.{u}) _⦋n⦌)
      (w : (pairingPairs q s r A : SSet.{u}) _⦋n⦌),
      u.1 = (pairingPairs.module q s r A).app _ w →
      (restrictionFst (selfModule.toBase q)).app _
          ((zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q) A).app _ (a, u)) =
        (selfDomain.fstVar q s r).app _ (Z.app _ (a, w)) :=
    fun a u w hu => (congrArg (fun k : NDelta.{u} 1 ⊗
        (fibre (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
          (NMarked.pt 0) : SSet.{u}) ⟶ selfModule q => k.app _ (a, u))
      (pullback.lift_fst _ _ _ : zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q) A ≫
        restrictionFst (selfModule.toBase q) = _)).trans
      ((congrArg (fun b => (leftModuleFamily.value q (selfModule.toBase q) (selfModule.toAlgebra q)
        A).app _ (a, b)) hu).trans
        (congrArg (fun k : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ selfModule q => k.app _ (a, w))
          hZ₁).symm)
  have hNσ : ((fibre (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (NMarked.pt 0) : SSet.{u}).σ 0 N).1 =
      (pairingPairs.module q s r A).app _ ((pairingPairs q s r A : SSet.{u}).σ 0 p) :=
    (congrArg (SimplicialObject.σ (algebraModules q A) 0) hN).trans (σ_naturality_apply _ 0 p).symm
  have hyσ : ((fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u}).σ 0 y).1 =
      P.app _ ((pairingPairs q s r A : SSet.{u}).σ 0 p) :=
    (congrArg (SimplicialObject.σ (leftModuleFamily q s r A) 0) hy).trans
      (σ_naturality_apply P 0 p).symm
  -- the edges of the family of pairs
  let pe : ∀ {a b : (NDelta.{u} 1) _⦋0⦌}, Edge a b →
      Edge (X := NDelta.{u} 1 ⊗ pairingPairs q s r A) (a, p) (b, p) :=
    fun d => pairEdge d (Edge.id p)
  let dl := NDelta.lastVertexEdge.{u} 1
  let df := NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2))
  let k₀ := atOrdinal (pairingPairs q s r A : SSet.{u}) 0 p
  let k₁ := atOrdinal (pairingPairs q s r A : SSet.{u}) 1 p
  let zl : Edge (Z.app _ k₁) (Z.app _ k₀) := (pe dl).map Z
  let zf : Edge (Z.app _ k₁) (Z.app _ k₀) := (pe df).map Z
  have hz₀ : (selfDomain.toBase q s r).app _ (Z.app _ k₀) = (pairingPairs.set q s r A).app _ p := by
    refine (congrArg (fun k : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ NMarked.{u} (Fin 2) =>
      k.app _ k₀) hZ).trans ?_
    refine Eq.trans ?_ (congrArg (fun k : pairingPairs q s r A ⟶ NMarked.{u} (Fin 2) => k.app _ p)
      pairingPairs.atZero_stepSets)
    exact congrArg ((pairingPairs.stepSets q s r A).app _) (Prod.ext
      (const_app_zero (X := (pairingPairs q s r A : SSet.{u})) (Y := NDelta.{u} 1) _ p).symm rfl)
  -- the edges of the second variable are coCartesian
  have hcomp : ∀ {a b c : M _⦋0⦌} (f : Edge a b) (g : Edge b c) (k : Edge a c),
      IsCoCartesianEdge s f.edge → IsCoCartesianEdge s g.edge →
        HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
          HomotopyCategory.homMk k.toTruncated → IsCoCartesianEdge s k.edge :=
    fun _ _ _ h₁ h₂ hk => IsCoCartesianEdge.comp_of_homMk_eq hs hk h₁ h₂
  let H' : ∀ k, Edge ((ι₀ ≫ H).app _ k) ((ι₁ ≫ H).app _ k) := component H rfl rfl
  have hH₀s : s.app _ (H' k₀).edge = (NMarked Unit).σ 0 (s.app _ ((ι₀ ≫ H).app _ k₀)) := by
    have hk : (leftModuleFamily.atZero (pairingPairs q s r A)).app _ p = k₀ := Prod.ext
      (const_app_zero (X := (pairingPairs q s r A : SSet.{u})) (Y := NDelta.{u} 1) _ p) rfl
    have h₀ : s.app _ (H' k₀).edge = (NMarked Unit).σ 0 ((pairingPairs.set q s r A ≫
        NMarked.relabel NMarked.keepSnd).app _ p) := by
      rw [← hk, ← component_fst_comp]
      refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
      rw [← const_comp, ← lift_whiskerRight_assoc, Category.assoc, Category.assoc, hHs]
      refine congrArg (lift (SSet.const p) (𝟙 Δ[1]) ≫ ·) ?_
      refine (whiskerRight_atZero_swap_uncurry _).trans ?_
      refine (congrArg (fun φ => lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry φ)
        (leftModuleFamily.atZero_whiskerLeft_assoc _ _)).trans ?_
      refine (congrArg (fun φ => lift (snd _ _) (fst _ _) ≫
          MonoidalClosed.uncurry (pairingPairs.set q s r A ≫ φ))
        (lift_const_nervePairArrow MarkedFin.forgetStepsRight.{u} MarkedFin.noSteps)).trans ?_
      refine (swap_uncurry_transformationArrow _ _).trans ?_
      rw [pairingPairs.forgetStepsRight_zero]
      exact whiskerRight_fst_assoc _ _ _
    refine h₀.trans (congrArg _ ?_)
    rw [← (H' k₀).src_eq, δ_naturality_apply, h₀]
    exact (δ_comp_σ_succ_apply (0 : Fin 1) _).symm
  have hH₀i : IsInvertibleEdge (H' k₀) := by
    obtain ⟨I⟩ := (hHc k₀).invStruct_of_degenerate hH₀s
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (H' k₀).edge) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  have hsndc : ∀ d : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) (NDelta.pt fun _ => ⦋0⦌),
      IsCoCartesianEdge s (((pe d).map Z).map (selfDomain.sndVar q s r)).edge := fun d => by
    have hid : ((pe d).map (ι₁ ≫ H)).edge =
        (Edge.id ((pairingPairs.object q s r A).app _ p)).edge :=
      (congrArg (fun k : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ M => k.app _ (pe d).edge) hH₁).trans
        ((congrArg ((pairingPairs.object q s r A).app _) (Edge.id_edge p)).trans
          ((σ_naturality_apply _ 0 p).trans (Edge.id_edge _).symm))
    obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (H' k₁).toTruncated ≫
      HomotopyCategory.homMk ((pe d).map (ι₁ ≫ H)).toTruncated)
    have hcc : IsCoCartesianEdge s c.edge := hcomp (H' k₁) ((pe d).map (ι₁ ≫ H)) c (hHc k₁)
      (hid.symm ▸ isCoCartesianEdge_of_isInvertibleEdge hs (Edge.id _)
        ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩) hc.symm
    obtain ⟨J⟩ := IsInvertibleEdge.nonempty_invStruct hH₀i
    have key : IsCoCartesianEdge s ((pe d).map (ι₀ ≫ H)).edge := by
      refine hcomp c J.inv _ hcc (isCoCartesianEdge_of_isInvertibleEdge hs J.inv
        ⟨({ inv := H' k₀, homInvId := J.invHomId, invHomId := J.homInvId } :
          J.inv.InvStruct).ofEq rfl⟩) ?_
      rw [hc, homMk_component_square H rfl rfl (pe d), Category.assoc,
        HomotopyCategory.homMk_comp_homMk J.homInvId.toTruncated]
      exact (congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)
    exact (congrArg (fun k : NDelta.{u} 1 ⊗ pairingPairs q s r A ⟶ M =>
      IsCoCartesianEdge s (k.app _ (pe d).edge)) hH₀).mp key
  -- the witness of the module, on the pairs
  obtain ⟨W₀, ε₀, π₀, α₀, hε₀s, hε₀, hπ₀, -, hα₀, hl₀, hf₀⟩ :=
    hfree.exists_edges hV (pullback.lift_snd _ _ _)
  have t₁ := hvS (NDelta.pt fun _ : Fin 1 => ⦋1⦌) N p hN
  have t₀ := hvS (NDelta.pt fun _ : Fin 1 => ⦋0⦌) N p hN
  have hx₁ : (restrictionFst (selfModule.toBase q)).app _ x₁ =
      (selfDomain.fstVar q s r).app _ z := by
    rw [← e₁.src_eq, δ_naturality_apply, he₁, ← δ_naturality_apply, e.src_eq]
  let ε₁ : Edge W₀ ((selfDomain.fstVar q s r).app _ (Z.app _ k₁)) :=
    Edge.mk ε₀.edge ε₀.src_eq (ε₀.tgt_eq.trans t₁)
  let π₁ : Edge W₀ ((selfDomain.fstVar q s r).app _ z) :=
    Edge.mk π₀.edge π₀.src_eq (π₀.tgt_eq.trans hx₁)
  let α₁ : Edge W₀ ((selfDomain.fstVar q s r).app _ (Z.app _ k₀)) :=
    Edge.mk α₀.edge α₀.src_eq (α₀.tgt_eq.trans t₀)
  have hvS₁ : ∀ d : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) (NDelta.pt fun _ => ⦋0⦌),
      (((pe d).map Z).map (selfDomain.fstVar q s r)).edge =
        (((pairEdge d (Edge.id N)).map
          (zeroValue q (selfModule.toBase q) (selfModule.toAlgebra q) A)).map
            (restrictionFst (selfModule.toBase q))).edge := fun d =>
    (hvS d.edge (Edge.id N).edge (Edge.id p).edge
      (by rw [Edge.id_edge, Edge.id_edge]; exact hNσ)).symm
  have hvM₁ : ∀ d : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) (NDelta.pt fun _ => ⦋0⦌),
      (((pairEdge d (Edge.id y)).map (zeroValue q s r A)).map (restrictionFst s)).edge =
        ((pe d).map v').edge := fun d =>
    hvM d.edge (Edge.id y).edge (Edge.id p).edge (by rw [Edge.id_edge, Edge.id_edge]; exact hyσ)
  have hlast : HomotopyCategory.homMk ε₁.toTruncated ≫
        HomotopyCategory.homMk (zl.map (selfDomain.fstVar q s r)).toTruncated =
      HomotopyCategory.homMk π₁.toTruncated ≫
        HomotopyCategory.homMk (e.map (selfDomain.fstVar q s r)).toTruncated :=
    homMk_comp_eq_of_edge_eq hl₀ rfl (hvS₁ dl) rfl he₁.symm
  have hfirst : HomotopyCategory.homMk ε₁.toTruncated ≫
        HomotopyCategory.homMk (zf.map (selfDomain.fstVar q s r)).toTruncated =
      HomotopyCategory.homMk α₁.toTruncated :=
    (homMk_comp_eq_of_edge_eq (a₁ := ε₁) (b₁ := zf.map (selfDomain.fstVar q s r)) (c₁ := α₁)
      (d₁ := Edge.id _) (d := Edge.id _)
      (hf₀.trans ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm)
      rfl (hvS₁ df) rfl (by rw [Edge.id_edge, Edge.id_edge, t₀])).trans
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  have hε₁s : (selfModule.toBase q).app _ ε₁.edge =
      (NMarked Unit).σ 0 ((selfModule.toBase q).app _ ((selfDomain.fstVar q s r).app _
        (Z.app _ k₁))) := by
    refine hε₀s.trans (congrArg _ ?_)
    rw [← t₁]
    refine (Eq.trans (restriction_condition _) (congrArg (NMarked.cut.{u}.app _) ?_)).symm
    exact congrArg (fun k : NDelta.{u} 1 ⊗ (fibre (leftModuleFamily.toBase q (selfModule.toBase q)
      (selfModule.toAlgebra q) A) (NMarked.pt 0) : SSet.{u}) ⟶ NDelta.{u} 1 =>
        k.app _ (atOrdinal _ 1 N)) (pullback.lift_snd _ _ _)
  obtain ⟨W, ε, π, α, hεs, hεi, hπ, hπb, hα, hl, hf⟩ := selfDomain.exists_witness h zl zf e
    (hz₀.trans hp) (hes.trans (congrArg _ hz₀.symm)) hsnd (hsndc df) (hsndc dl) ε₁ π₁ α₁ hε₁s
    (isInvertibleEdge_of_edge_eq (f := ε₀.map (selfModule.toAlgebra q)) rfl hε₀) hπ₀ hα₀
    hlast hfirst
  -- the action and the natural equivalence carry it to the module
  let θ : ∀ k, Edge ((Z ≫ act).app _ k) (v'.app _ k) := component Θ hΘ₀ hΘ₁
  have hΘs : ∀ k, s.app _ (θ k).edge = (NMarked Unit).σ 0 (s.app _ ((Z ≫ act).app _ k)) :=
    fun k => by
      refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
      have e : Θ ≫ s = fst _ _ ≫ (Z ≫ act) ≫ s := by
        refine (congrArg (Θ ≫ ·) h.toAlgebraOver_snd).symm.trans ?_
        rw [← Category.assoc, hΘ]
        simp only [Category.assoc, h.toAlgebraOver_snd]
      rw [Category.assoc, e, component_fst_comp]
      rfl
  have hbase : ∀ k, s.app _ ((Z ≫ act).app _ k) = s.app _ (v'.app _ k) := fun k => by
    rw [← (θ k).tgt_eq, δ_naturality_apply, hΘs]
    exact (δ_comp_σ_self_apply (0 : Fin 1) _).symm
  have hΘinv : ∀ k, IsInvertibleEdge (θ k) := fun k =>
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hΘi k)
  let F := HomotopyAction.toBaseHo act
  obtain ⟨ε', hε'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (ε.map act).toTruncated ≫
    HomotopyCategory.homMk (θ k₁).toTruncated)
  obtain ⟨α', hα'⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (α.map act).toTruncated ≫
    HomotopyCategory.homMk (θ k₀).toTruncated)
  have hsq : ∀ d : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) (NDelta.pt fun _ => ⦋0⦌),
      HomotopyCategory.homMk (θ k₁).toTruncated ≫
          HomotopyCategory.homMk ((pe d).map v').toTruncated =
        HomotopyCategory.homMk (((pe d).map Z).map act).toTruncated ≫
          HomotopyCategory.homMk (θ k₀).toTruncated := fun d =>
    homMk_component_square Θ hΘ₀ hΘ₁ (pe d)
  have u₁ := hvM (NDelta.pt fun _ : Fin 1 => ⦋1⦌) y p hy
  have u₀ := hvM (NDelta.pt fun _ : Fin 1 => ⦋0⦌) y p hy
  have hxz : (restrictionFst s).app _ x = act.app _ z := by
    rw [← e'.src_eq, δ_naturality_apply, he', ec.src_eq]
  let εF : Edge (act.app _ W) ((restrictionFst s).app _
      ((zeroValue q s r A).app _ (atOrdinal _ 1 y))) :=
    Edge.mk ε'.edge ε'.src_eq (ε'.tgt_eq.trans u₁.symm)
  let πF : Edge (act.app _ W) ((restrictionFst s).app _ x) :=
    Edge.mk (π.map act).edge (π.map act).src_eq ((π.map act).tgt_eq.trans hxz.symm)
  let αF : Edge (act.app _ W) ((restrictionFst s).app _
      ((zeroValue q s r A).app _ (atOrdinal _ 0 y))) :=
    Edge.mk α'.edge α'.src_eq (α'.tgt_eq.trans u₀.symm)
  have hεs' : s.app _ (ε.map act).edge = (NMarked Unit).σ 0 (s.app _ ((Z ≫ act).app _ k₁)) := by
    have hb : ∀ {n : ℕ} (w : (selfDomain q s r) _⦋n⦌), s.app _ (act.app _ w) =
        (NMarked.relabel NMarked.keepBoth).app _ ((selfDomain.toBase q s r).app _ w) :=
      fun w => congrArg (fun k : selfDomain q s r ⟶ NMarked.{u} Unit => k.app _ w) ha.comp_base
    refine (hb ε.edge).trans (((congrArg _ hεs).trans (σ_naturality_apply _ _ _)).trans ?_)
    exact congrArg _ (hb (Z.app _ k₁)).symm
  refine isFreeArrow_of_edges h (pullback.lift_snd _ _ _) he's εF πF αF ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ((app_edge_eq_of_degenerate s hε'.symm).2 hεs').trans ((hΘs k₁).trans (congrArg _ ?_))
    refine (hbase k₁).trans ((congrArg (s.app _) u₁.symm).trans ((restriction_condition _).trans
      (congrArg (NMarked.cut.{u}.app _) ?_)))
    exact congrArg (fun k : NDelta.{u} 1 ⊗ (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0)
      : SSet.{u}) ⟶ NDelta.{u} 1 => k.app _ (atOrdinal _ 1 y)) (pullback.lift_snd _ _ _)
  · refine isInvertibleEdge_of_edge_eq (f := ε'.map r) rfl
      ((isInvertibleEdge_iff_isIso_class _).2 ?_)
    have i₁ : IsInvertibleEdge ((ε.map act).map r) := isInvertibleEdge_of_edge_eq
      (f := ε.map (selfDomain.toAlgebra q s r))
      (congrArg (fun k : selfDomain q s r ⟶ V => k.app _ ε.edge) ha.comp_algebra).symm hεi
    have j₁ := (isInvertibleEdge_iff_isIso_class _).1 i₁
    have j₂ := (isInvertibleEdge_iff_isIso_class _).1 ((hΘinv k₁).map r)
    have e : (HomotopyAction.toBaseHo r).map (HomotopyCategory.homMk ε'.toTruncated) =
        HomotopyCategory.homMk ((ε.map act).map r).toTruncated ≫
          HomotopyCategory.homMk ((θ k₁).map r).toTruncated :=
      (congrArg (HomotopyAction.toBaseHo r).map hε').trans (Functor.map_comp _ _ _)
    change IsIso ((HomotopyAction.toBaseHo r).map (HomotopyCategory.homMk ε'.toTruncated))
    rw [e]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ j₁ j₂
  · exact ha.isCoCartesianEdge_map _ hπ
  · obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk (θ k₁).toTruncated ≫
      HomotopyCategory.homMk ((pe dl).map v').toTruncated)
    have hb : s.app _ (π.map act).edge = s.app _ ((zl.map act)).edge :=
      (congrArg (fun k : selfDomain q s r ⟶ NMarked.{u} Unit => k.app _ π.edge) ha.comp_base).trans
        ((congrArg ((NMarked.relabel NMarked.keepBoth).app _) hπb).trans
          (congrArg (fun k : selfDomain q s r ⟶ NMarked.{u} Unit => k.app _ zl.edge)
            ha.comp_base).symm)
    refine hb.trans (((app_edge_eq_of_degenerate s ((hsq dl).symm.trans hc.symm)).1
      (hΘs k₀)).symm.trans (((app_edge_eq_of_degenerate s hc.symm).2 ?_).trans ?_))
    · exact (hΘs k₁).trans (congrArg _ (hbase k₁))
    · refine (congrArg (s.app _) (hvM₁ dl).symm).trans ((restriction_condition _).trans
        (congrArg (NMarked.cut.{u}.app _) ?_))
      exact congrArg (fun k : NDelta.{u} 1 ⊗ (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0)
        : SSet.{u}) ⟶ NDelta.{u} 1 => k.app _ (pairEdge dl (Edge.id y)).edge)
          (pullback.lift_snd _ _ _)
  · exact hcomp (α.map act) (θ k₀) α' (ha.isCoCartesianEdge_map _ hα)
      (isCoCartesianEdge_of_isInvertibleEdge hs (θ k₀)
        ⟨(IsInvertibleEdge.nonempty_invStruct (hΘinv k₀)).some.ofEq rfl⟩) hα'.symm
  · refine homMk_comp_eq_of_edge_eq (a := ε') (b := (pe dl).map v') (c := π.map act) (d := ec) ?_
      rfl (hvM₁ dl) rfl he'
    rw [hε', ← hec, Category.assoc]
    exact (congrArg (_ ≫ ·) (hsq dl)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (((F.map_comp _ _).symm.trans (congrArg F.map hl)).trans
        (F.map_comp _ _))).trans (Category.assoc _ _ _)))
  · refine (homMk_comp_eq_of_edge_eq (a := ε') (b := (pe df).map v') (c := α') (d := Edge.id _)
      (a₁ := εF) (c₁ := αF) (d₁ := Edge.id _) ?_ rfl (hvM₁ df) rfl
      (by rw [Edge.id_edge, Edge.id_edge, u₀])).trans
      ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
    rw [hε', hα', Category.assoc]
    exact (congrArg (_ ≫ ·) (hsq df)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) ((F.map_comp _ _).symm.trans (congrArg F.map hf))).trans
        ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm))

end InfinityCat
