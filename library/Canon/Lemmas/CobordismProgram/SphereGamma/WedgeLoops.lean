import Canon.Lemmas.CobordismProgram.SphereGamma.Interleaving
import Canon.Lemmas.CobordismProgram.SphereGamma.WedgeSqueeze
import Canon.Lemmas.InfinityCat.SingularKan
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# The colimit of the loops of a wedge is a product

For a spectrum `E` the singular simplicial sets of the loop spaces `Ω^q E_q` form a sequence along
the suspensions. When `W` is the wedge of `U` and `V`, the two projections induce a weak homotopy
equivalence from the colimit for `W` to the product of the colimits for `U` and for `V`: after one
suspension a loop of `W` is the concatenation of its two projections, by homotopies which the
projections carry into each other. No connectivity of the spectra enters.

The transition maps are parameters, known only by their values, so that the statement applies to
any definition of these sequences.

## Main definitions

* `CobordismProgram.SphereGamma.singFamily`: the simplicial homotopy of a continuous family.
* `CobordismProgram.SphereGamma.pairSequence`: the sequence of products.

## Main results

* `CobordismProgram.SphereGamma.IsWedge.isWeakEquivalence_lift_colimMap`: wedges go to products.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval Topology

noncomputable section

namespace CobordismProgram.SphereGamma

open SequentialSpectrum

section Family

variable {X Y X' Y' : TopCat.{0}}

/-- The map of singular simplicial sets `Sing X × Δ¹ ⟶ Sing Y` of a continuous family of maps
`X → Y` over the interval. -/
def singFamily (F : C(I × X, Y)) :
    TopCat.toSSet.obj X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y :=
  (show TopCat.Homotopy
      (TopCat.ofHom (F.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))))
      (TopCat.ofHom (F.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)))) from
    ⟨F, fun _ => rfl, fun _ => rfl⟩).toSSet.h

/-- A family starts at the map of singular simplicial sets of its first member. -/
theorem ι₀_singFamily (F : C(I × X, Y)) (f : X ⟶ Y) (hf : ∀ x, F (0, x) = f x) :
    SSet.ι₀ ≫ singFamily F = TopCat.toSSet.map f := by
  rw [singFamily, SSet.Homotopy.h₀]
  exact congrArg TopCat.toSSet.map (TopCat.hom_ext (ContinuousMap.ext hf))

/-- A family ends at the map of singular simplicial sets of its last member. -/
theorem ι₁_singFamily (F : C(I × X, Y)) (f : X ⟶ Y) (hf : ∀ x, F (1, x) = f x) :
    SSet.ι₁ ≫ singFamily F = TopCat.toSSet.map f := by
  rw [singFamily, SSet.Homotopy.h₁]
  exact congrArg TopCat.toSSet.map (TopCat.hom_ext (ContinuousMap.ext hf))

/-- Maps that carry one family to another carry their singular maps to each other. -/
theorem singFamily_naturality (F : C(I × X, Y)) (F' : C(I × X', Y')) (a : X ⟶ X') (b : Y ⟶ Y')
    (hab : ∀ t x, F' (t, a x) = b (F (t, x))) :
    TopCat.toSSet.map a ▷ Δ[1] ≫ singFamily F' = singFamily F ≫ TopCat.toSSet.map b := by
  simp only [singFamily, TopCat.Homotopy.toSSet, Category.assoc]
  rw [← whisker_exchange_assoc, Functor.LaxMonoidal.μ_natural_left_assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  congr 3
  ext p
  exact hab _ _

end Family

/-- The loops of length `q` in the `q`-th space of a spectrum. -/
abbrev loops (E : SequentialSpectrum.{0}) (q : ℕ) : TopCat.{0} :=
  TopCat.of (GenLoop (Fin q) (E.space q) (E.base q))

/-- The singular simplicial sets of the loops, along given transition maps. -/
abbrev loopsSequence (E : SequentialSpectrum.{0}) (s : ∀ q, loops E q ⟶ loops E (q + 1)) :
    ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun q => TopCat.toSSet.map (s q)

variable {U V W : SequentialSpectrum.{0}}

/-- The pairs of loops at a stage. -/
abbrev pairStage (U V : SequentialSpectrum.{0}) (q : ℕ) : TopCat.{0} :=
  TopCat.of (GenLoop (Fin q) (U.space q) (U.base q) × GenLoop (Fin q) (V.space q) (V.base q))

variable (su : ∀ q, loops U q ⟶ loops U (q + 1)) (sv : ∀ q, loops V q ⟶ loops V (q + 1))

/-- The transition of both loops. -/
def pairSuspension (q : ℕ) : pairStage U V q ⟶ pairStage U V (q + 1) :=
  TopCat.ofHom (((su q).hom.comp ContinuousMap.fst).prodMk ((sv q).hom.comp ContinuousMap.snd))

/-- The sequence of the singular simplicial sets of the pairs of loops. -/
def pairSequence : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun q => TopCat.toSSet.map (pairSuspension su sv q)

/-- The first of the two loops. -/
def pairFst : pairSequence su sv ⟶ loopsSequence U su :=
  NatTrans.ofSequence (fun q => TopCat.toSSet.map (TopCat.ofHom ContinuousMap.fst)) fun q => by
    simp only [pairSequence, Functor.ofSequence_map_homOfLE_succ]
    exact (TopCat.toSSet.map_comp _ _).symm.trans (TopCat.toSSet.map_comp _ _)

/-- The second of the two loops. -/
def pairSnd : pairSequence su sv ⟶ loopsSequence V sv :=
  NatTrans.ofSequence (fun q => TopCat.toSSet.map (TopCat.ofHom ContinuousMap.snd)) fun q => by
    simp only [pairSequence, Functor.ofSequence_map_homOfLE_succ]
    exact (TopCat.toSSet.map_comp _ _).symm.trans (TopCat.toSSet.map_comp _ _)

/-- The map from the colimit of the pairs to the pairs of the colimits. -/
def pairComparison :
    colimit (pairSequence su sv) ⟶ colimit (loopsSequence U su) ⊗ colimit (loopsSequence V sv) :=
  lift (colimMap (pairFst su sv)) (colimMap (pairSnd su sv))

/-- Sequential colimits commute with products of two factors. -/
instance isIso_pairComparison : IsIso (pairComparison su sv) := by
  have : ∀ k, IsIso ((pairComparison su sv).app k) := fun ⟨⟨n⟩⟩ => by
    let e (T : TopCat.{0}) : (Δ[n] ⟶ TopCat.toSSet.obj T) ≃ C(_, T) :=
      SSet.yonedaEquiv.trans (T.toSSetObjEquiv _)
    let pair (q : ℕ) (u : Δ[n] ⟶ (loopsSequence U su).obj q)
        (v : Δ[n] ⟶ (loopsSequence V sv).obj q) :
        Δ[n] ⟶ (pairSequence su sv).obj q :=
      (e (pairStage U V q)).symm ((e (loops U q) u).prodMk (e (loops V q) v))
    have e_map {S T : TopCat.{0}} (g : S ⟶ T) (x : Δ[n] ⟶ TopCat.toSSet.obj S) :
        e T (x ≫ TopCat.toSSet.map g) = g.hom.comp (e S x) := by
      simp only [e, Equiv.trans_apply, SSet.yonedaEquiv_comp]
      rfl
    have pair_fst (q : ℕ) (u v) : pair q u v ≫ (pairFst su sv).app q = u := by
      refine (e (loops U q)).injective ((e_map _ _).trans ?_)
      rw [Equiv.apply_symm_apply]
      rfl
    have pair_snd (q : ℕ) (u v) : pair q u v ≫ (pairSnd su sv).app q = v := by
      refine (e (loops V q)).injective ((e_map _ _).trans ?_)
      rw [Equiv.apply_symm_apply]
      rfl
    have pair_eta (q : ℕ) (x y : Δ[n] ⟶ (pairSequence su sv).obj q)
        (h₁ : x ≫ (pairFst su sv).app q = y ≫ (pairFst su sv).app q)
        (h₂ : x ≫ (pairSnd su sv).app q = y ≫ (pairSnd su sv).app q) : x = y := by
      refine (e (pairStage U V q)).injective ?_
      refine ContinuousMap.ext fun t => Prod.ext ?_ ?_
      · have h := congrArg (e (loops U q)) h₁
        erw [e_map (TopCat.ofHom ContinuousMap.fst) x,
          e_map (TopCat.ofHom ContinuousMap.fst) y] at h
        exact congrArg (fun w => w t) h
      · have h := congrArg (e (loops V q)) h₂
        erw [e_map (TopCat.ofHom ContinuousMap.snd) x,
          e_map (TopCat.ofHom ContinuousMap.snd) y] at h
        exact congrArg (fun w => w t) h
    have hf : Function.Bijective fun x : Δ[n] ⟶ colimit (pairSequence su sv) =>
        x ≫ pairComparison su sv := by
      constructor
      · intro x y hxy
        obtain ⟨a, x, rfl⟩ := exists_stage (colimit.isColimit _) x
        obtain ⟨b, y, rfl⟩ := exists_stage (colimit.isColimit _) y
        have hU := congrArg (· ≫ fst _ _) hxy
        have hV := congrArg (· ≫ snd _ _) hxy
        dsimp only [pairComparison] at hU hV
        simp only [Category.assoc, lift_fst, lift_snd, colimit.cocone_ι, ι_colimMap] at hU hV
        let x' := x ≫ (pairSequence su sv).map (homOfLE (le_max_left a b))
        let y' := y ≫ (pairSequence su sv).map (homOfLE (le_max_right a b))
        obtain ⟨c, hc, eU⟩ := exists_stage_eq (colimit.isColimit (loopsSequence U su))
          (x' ≫ (pairFst su sv).app _) (y' ≫ (pairFst su sv).app _) (by simpa [x', y'] using hU)
        obtain ⟨d, hd, eV⟩ := exists_stage_eq (colimit.isColimit (loopsSequence V sv))
          (x' ≫ (pairSnd su sv).app _) (y' ≫ (pairSnd su sv).app _) (by simpa [x', y'] using hV)
        have key : x' ≫ (pairSequence su sv).map (homOfLE (hc.trans (le_max_left c d))) =
            y' ≫ (pairSequence su sv).map (homOfLE (hc.trans (le_max_left c d))) := by
          refine pair_eta _ _ _ ?_ ?_
          · simp only [Category.assoc, NatTrans.naturality]
            rw [← homOfLE_comp hc (le_max_left c d), Functor.map_comp]
            simpa only [Category.assoc] using congrArg (· ≫ (loopsSequence U su).map _) eU
          · simp only [Category.assoc, NatTrans.naturality]
            rw [← homOfLE_comp hd (le_max_right c d), Functor.map_comp]
            simpa only [Category.assoc] using congrArg (· ≫ (loopsSequence V sv).map _) eV
        simpa [x', y'] using congrArg (· ≫ colimit.ι (pairSequence su sv) _) key
      · intro w
        obtain ⟨a, u, hu⟩ := exists_stage (colimit.isColimit (loopsSequence U su)) (w ≫ fst _ _)
        obtain ⟨b, v, hv⟩ := exists_stage (colimit.isColimit (loopsSequence V sv)) (w ≫ snd _ _)
        refine ⟨pair (max a b) (u ≫ (loopsSequence U su).map (homOfLE (le_max_left a b)))
          (v ≫ (loopsSequence V sv).map (homOfLE (le_max_right a b))) ≫
            colimit.ι (pairSequence su sv) _,
          CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
        · simpa [pairComparison, reassoc_of% pair_fst] using hu
        · simpa [pairComparison, reassoc_of% pair_snd] using hv
    refine (isIso_iff_bijective _).2 ⟨fun x y hxy => ?_, fun z => ?_⟩
    · refine SSet.yonedaEquiv.symm.injective (hf.1 ?_)
      refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans (Eq.trans ?_
        (SSet.yonedaEquiv_comp _ _).symm))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hxy
    · obtain ⟨x, hx⟩ := hf.2 (SSet.yonedaEquiv.symm z)
      exact ⟨SSet.yonedaEquiv x, (SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv hx).trans (Equiv.apply_symm_apply _ _))⟩
  exact NatIso.isIso_of_isIso_app _

variable {su sv} {i : U ⟶ W} {j : V ⟶ W} {p : W ⟶ U} {q : W ⟶ V}

/-- **The colimit of the loops of a wedge is the product**: the two projections induce a weak
homotopy equivalence of the colimits along the suspensions. -/
theorem IsWedge.isWeakEquivalence_lift_colimMap (h : IsWedge U V W i j p q)
    {sw : ∀ k, loops W k ⟶ loops W (k + 1)} (hu : ∀ k γ, su k γ = U.suspendLoop k k γ)
    (hv : ∀ k γ, sv k γ = V.suspendLoop k k γ) (hw : ∀ k γ, sw k γ = W.suspendLoop k k γ)
    (P : loopsSequence W sw ⟶ loopsSequence U su) (Q : loopsSequence W sw ⟶ loopsSequence V sv)
    (hP : ∀ k, P.app k = TopCat.toSSet.map (TopCat.ofHom (loopMap p k k)))
    (hQ : ∀ k, Q.app k = TopCat.toSSet.map (TopCat.ofHom (loopMap q k k))) :
    HigherCat.IsWeakEquivalence (lift (colimMap P) (colimMap Q)) := by
  have (k : ℕ) : SSet.KanComplex ((loopsSequence W sw).obj k) := TopCat.kanComplex_toSSet_obj _
  have (k : ℕ) : SSet.KanComplex ((pairSequence su sv).obj k) := TopCat.kanComplex_toSSet_obj _
  let S : loopsSequence W sw ⟶ pairSequence su sv := NatTrans.ofSequence
    (fun k => TopCat.toSSet.map (TopCat.ofHom ((loopMap p k k).prodMk (loopMap q k k))))
    fun k => by
      simp only [pairSequence, Functor.ofSequence_map_homOfLE_succ]
      refine (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map
        (TopCat.hom_ext (ContinuousMap.ext fun γ => ?_))).trans (TopCat.toSSet.map_comp _ _))
      refine Prod.ext ?_ ?_
      · exact (congrArg (loopMap p _ _) (hw k γ)).trans ((GenLoop.ext _ _ fun y =>
          p.app_structMap k (y 0) _).trans (hu k (loopMap p k k γ)).symm)
      · exact (congrArg (loopMap q _ _) (hw k γ)).trans ((GenLoop.ext _ _ fun y =>
          q.app_structMap k (y 0) _).trans (hv k (loopMap q k k γ)).symm)
  let M (k : ℕ) : C(I × pairStage U V k, pairStage U V (k + 1)) :=
    ((reparamLoop U leftTime leftTime_start leftTime_end k k).comp
        (ContinuousMap.fst.prodMk (ContinuousMap.fst.comp ContinuousMap.snd))).prodMk
      ((reparamLoop V rightTime rightTime_start rightTime_end k k).comp
        (ContinuousMap.fst.prodMk (ContinuousMap.snd.comp ContinuousMap.snd)))
  have hS : HigherCat.IsWeakEquivalence (colimMap S) := by
    refine isWeakEquivalence_of_interleaving S (colimit.isColimit _) (colimit.isColimit _) _
      (fun k => ι_colimMap _ k)
      (fun k => TopCat.toSSet.map (TopCat.ofHom (IsWedge.join i j k k)))
      (fun k => singFamily (X := loops W k) (Y := loops W (k + 1)) (h.squeeze k k))
      (fun k => singFamily (M k)) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_)
      fun k => ?_
    · rw [Functor.ofSequence_map_homOfLE_succ]
      exact ι₀_singFamily (X := loops W k) _ _ fun γ => (h.squeeze_zero k k γ).trans (hw k γ).symm
    · exact (ι₁_singFamily (X := loops W k) _ (_ ≫ _) fun γ => h.squeeze_one k k γ).trans
        (TopCat.toSSet.map_comp _ _)
    · simp only [pairSequence, Functor.ofSequence_map_homOfLE_succ]
      exact ι₀_singFamily (X := pairStage U V k) _ _ fun r => Prod.ext
        ((reparamLoop_eq_suspendLoop leftTime leftTime_start leftTime_end leftTime_zero _).trans
          (hu k r.1).symm)
        ((reparamLoop_eq_suspendLoop rightTime rightTime_start rightTime_end rightTime_zero
          _).trans (hv k r.2).symm)
    · exact (ι₁_singFamily (X := pairStage U V k) _ (_ ≫ _) fun r => Prod.ext
        (h.loopMap_fst_join k k r).symm (h.loopMap_snd_join k k r).symm).trans
        (TopCat.toSSet.map_comp _ _)
    · exact singFamily_naturality (X := loops W k) _ _ _ _ fun t γ => Prod.ext
        (h.loopMap_fst_squeeze k k (t, γ)).symm (h.loopMap_snd_squeeze k k (t, γ)).symm
  have eP : S ≫ pairFst su sv = P := NatTrans.ext (funext fun k =>
    ((TopCat.toSSet.map_comp (TopCat.ofHom ((loopMap p k k).prodMk (loopMap q k k)))
      (TopCat.ofHom ContinuousMap.fst)).symm.trans (hP k).symm))
  have eQ : S ≫ pairSnd su sv = Q := NatTrans.ext (funext fun k =>
    ((TopCat.toSSet.map_comp (TopCat.ofHom ((loopMap p k k).prodMk (loopMap q k k)))
      (TopCat.ofHom ContinuousMap.snd)).symm.trans (hQ k).symm))
  have e : lift (colimMap P) (colimMap Q) = colimMap S ≫ pairComparison su sv := by
    rw [pairComparison, comp_lift, ← eP, ← eQ]
    congr 1 <;> exact colimit.hom_ext fun k => by simp
  rw [e]
  exact hS.comp (HigherCat.isWeakEquivalence_of_isIso _)

end CobordismProgram.SphereGamma
