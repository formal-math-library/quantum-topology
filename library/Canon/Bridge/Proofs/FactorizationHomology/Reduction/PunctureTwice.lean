/-
Acting twice along the collar of a puncture, at the site of the puncture.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarMorphisms
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarSiteTwice
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PunctureTwiceLoop

/-!
# Two planes at the site of a puncture

The data comparing acting twice on tame planes beside the disc of a collar with attaching twice at
the site of the puncture: two planes at the two discs, the halves moved to round discs, the
isotopy of associativity and the loop.

* `punctureTwice`: the two planes; `punctureMulBack`, `punctureHalvesBack`: the halves.
* `exists_punctureTwice_assoc`: the isotopy of associativity of tame planes serves.
* `exists_punctureTwice_loop`: a loop of tame planes over the loop near the point serves.
-/

universe w uA uM uS

open CategoryTheory Set InfinityCat InfinityCat.OperadicNerve FactorizationHomology.Disk2Op
open Canon (DiscConfiguration swapFirst)

noncomputable section

namespace FactorizationHomology.Bridge

open MarkedPointSurface DiskFunctor

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)
  {S S' : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)
  {c : Surface.plane.{w + 1} false ⟶ S'} (hp : Surface.IsProperAtEnd c)
  (hcj : c ≫ j = Surface.punctureMap ≫ e)
  {A : Type uA} [Category A] (K : PlaneCoordinates (unmarkedPart 𝔾) A)
  {M : Type uM} [Category M] (eM : M ≌ (unmarkedPart 𝔾).obj ⟨Mfld2Op.single S', trivial⟩)
  [(pairingFunctor K (X₀ := ⟨Mfld2Op.single S', trivial⟩)
    (Xd := ⟨Mfld2Op.withDisk S', trivial⟩) (Fam.memberHom (Mfld2Op.withDisk S') 0)
    (Fam.memberHom (Mfld2Op.withDisk S') 1)).IsEquivalence]
  {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map (smoothModel S' K.mem).system (DiscSystem.disc o)}
  {J : Canon.DiscJoining o o} {L : DiscSystem.JoinLift φ J}
  (B : (collarElements K (h₀ := trivial) trivial eM c hp).Beside (smoothModel S' K.mem) L.join)
  (y₀ : TamePlanes S' 0) (hB : B.beside 0 y₀ = besideDisc S' 0 y₀)

/-- Two planes at the two discs, alone and beside the punctured surface. -/
def punctureTwice : (punctureMorphisms hr hp h hG K eM hcj).Twice B y₀ where
  two := planesPairHom
  two_fst := planesPairHom_fst.trans (Category.comp_id _).symm
  two_snd := planesPairHom_snd.trans (Category.comp_id _).symm
  twice := twicePlanesHom S'
  twice_fst := (twicePlanesHom_keepFirstTwo y₀).trans
    (congrArg (fun f => unmarkedFamilies.map (pick (fun _ : Fin 1 => (0 : Fin 2)) ≫ f) ≫
      withDiskPairHom S') hB.symm)
  twice_snd := (twicePlanesHom_discs S').2.trans (Category.comp_id _).symm

/-- The halves moved to round discs, at the disc of the site. -/
def punctureMulBack :
    Path ((punctureTwice h hG hr hp hcj K eM B y₀ hB).two ≫
        (planeOperations h hG planesBraidPath).mulMap)
      (unmarkedFamilies.map (configHom (DiscConfiguration.pair 0)) ≫
        (punctureMorphisms hr hp h hG K eM hcj).disc) :=
  mulBackPath

theorem punctureMulBack_apply (t : unitInterval) :
    punctureMulBack h hG hr hp hcj K eM B y₀ hB t = unmarkedFamilies.map (pairBack t) :=
  rfl

/-- The halves moved to round discs, beside the punctured surface. -/
def punctureHalvesBack :
    Path ((punctureTwice h hG hr hp hcj K eM B y₀ hB).twice ≫ (punctureSite h hG hr).product)
      (unmarkedFamilies.map (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) ≫
        (punctureMorphisms hr hp h hG K eM hcj).withDisc) :=
  (halvesBackPath y₀).cast rfl (congrArg (fun f =>
    unmarkedFamilies.map (configHom (DiscConfiguration.pair 0) ≫ f) ≫ withDiskPairHom S') hB)

theorem punctureHalvesBack_fst (t : unitInterval) :
    punctureHalvesBack h hG hr hp hcj K eM B y₀ hB t ≫ (punctureSite h hG hr).pair.fst =
      (punctureTwice h hG hr hp hcj K eM B y₀ hB).twice ≫ (punctureSite h hG hr).product ≫
        (punctureSite h hG hr).pair.fst :=
  halvesBackPath_fst y₀ t

theorem punctureHalvesBack_snd (t : unitInterval) :
    punctureHalvesBack h hG hr hp hcj K eM B y₀ hB t ≫ (punctureSite h hG hr).pair.snd =
      punctureMulBack h hG hr hp hcj K eM B y₀ hB t :=
  halvesBackPath_snd y₀ t

include hB in
/-- **Associativity**: a path of tame planes with the values of the isotopy of associativity is,
reversed, associativity at the site followed by the halves. -/
theorem exists_punctureTwice_assoc
    (γ : Path ((smoothModel S' K.mem).system.pre (DiscConfiguration.pair 0) (L.join 0 y₀))
      ((smoothModel S' K.mem).system.pre (DiscConfiguration.relabel (swapFirst 0))
        (L.join 1 (L.join 0 y₀))))
    (hγ : ∀ t, γ t = tameAssocPath y₀ c hp t) :
    let H := punctureTwice h hG hr hp hcj K eM B y₀ hB
    let Γ := punctureHalvesBack h hG hr hp hcj K eM B y₀ hB
    let O := punctureSite h hG hr
    ∃ Δ : Path (H.twice ≫ O.first ≫ O.attach)
        ((unmarkedFamilies.map (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) ≫
          (punctureMorphisms hr hp h hG K eM hcj).withDisc) ≫ O.attach),
      (∀ t, Δ t = unmarkedFamilies.map
          ((smoothModel S' K.mem).map 2 (γ (unitInterval.symm t))) ≫
        (punctureMorphisms hr hp h hG K eM hcj).base) ∧
      ((pathPrecomp coveringClass.continuous_comp H.twice O.assocPath
          (h := H.twice ≫ O.first ≫ O.attach) (h' := H.twice ≫ O.product ≫ O.attach) rfl rfl).trans
        (pathPostcomp coveringClass.continuous_comp Γ O.attach
          (h := H.twice ≫ O.product ≫ O.attach) (Category.assoc _ _ _) rfl)).Homotopic Δ := by
  intro H Γ O
  refine ⟨_, fun t => ?_, Path.Homotopic.refl _⟩
  refine Eq.trans (trans_apply_congr (p := pathPrecomp coveringClass.continuous_comp
      (twicePlanesHom S') (insAssocPath hr)
      (h := twicePlanesHom S' ≫ insBesideHom hr ≫ insHom hr)
      (h' := twicePlanesHom S' ≫ besideMulHom (unmarked S') ≫ insHom hr) rfl rfl)
    (q := pathPostcomp coveringClass.continuous_comp (halvesBackPath y₀) (insHom hr)
      (h := twicePlanesHom S' ≫ besideMulHom (unmarked S') ≫ insHom hr) (Category.assoc _ _ _) rfl)
    (fun _ => rfl) (fun _ => rfl) t) ((assocBackPath_apply y₀ hr hcj hp t).trans ?_)
  rw [hγ]
  exact (Category.comp_id _).symm

include hB in
/-- **The loop**: tame planes over the loop near the point give the loop of the site. -/
theorem exists_punctureTwice_loop
    (δ : Path ((smoothModel S' K.mem).system.pre (DiscConfiguration.relabel (swapFirst 0))
        (L.join 1 (L.join 0 y₀)))
      ((smoothModel S' K.mem).system.pre (DiscConfiguration.relabel (swapFirst 0))
        (L.join 1 (L.join 0 y₀))))
    (hδ : ∀ t i, (δ t).planes.1 i ≫ j = (Puncture.loopPlanesAt e t).1 i) :
    let H := punctureTwice h hG hr hp hcj K eM B y₀ hB
    let O := punctureSite h hG hr
    ∃ Δ : Path (H.twice ≫ O.first ≫ O.attach) (H.twice ≫ O.first ≫ O.attach),
      (∀ t, Δ t = unmarkedFamilies.map ((smoothModel S' K.mem).map 2 (δ t)) ≫
        (punctureMorphisms hr hp h hG K eM hcj).base) ∧
      (pathPrecomp coveringClass.continuous_comp (H.twice ≫ O.first) O.loopPath
        (h := H.twice ≫ O.first ≫ O.attach) (h' := H.twice ≫ O.first ≫ O.attach)
        (Category.assoc _ _ _) (Category.assoc _ _ _)).Homotopic Δ :=
  ⟨nearLoopPlanes hr,
    fun t => (nearLoopPlanes_apply hr t (hδ t)).trans (Category.comp_id _).symm,
    nearLoopPlanes_homotopic hr⟩

end FactorizationHomology.Bridge

end
