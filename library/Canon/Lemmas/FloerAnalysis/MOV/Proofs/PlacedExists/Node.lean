/-
An admissible diagram placed at a node that carries a knot.
-/
import Canon.Bridge.Proofs.Export.Surgery.SideExtension
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.FloerAnalysis.MOV.IsotopyTrans
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedExists.Discs
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlacedExists.Feet
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceOfSide

/-!
# Admissible diagrams of nodes

The cores of the two kinds of saddles of a node that carries a knot are two systems on the middle
surface off the two feet, and they bound discs off the knot on the two sides.  An isotopy off the
feet puts them in admissible position, and the discs follow it.

## Main results

* `FloerAnalysis.MOV.exists_isKnotPlaced_lowSide`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

open Canon

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M}

/-- The cores of the saddles of index one are smoothly embedded disjoint circles with connected
complement, and a set off the cores is off the circles. -/
theorem exists_coreSystem (m : H.MiddleSurface) {g : ℕ} (e : Fin g ≃ H.zeros 1) :
    ∃ a : Fin g → Circle → m.surface.carrier,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i)) ∧
      (∀ i, range (a i) = m.comingFrom (e i).1) ∧
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) ∧
      IsPreconnected (⋃ i, range (a i))ᶜ := by
  obtain ⟨B⟩ := m.nonempty_saddleBands
  have hB : IsCutSystem fun i => B.core (e i) := B.isCutSystem_core e e.injective
  choose a ha har using fun i => (B.core (e i)).exists_circle_range_eq m.surface.orientation
  refine ⟨a, ha, fun i => (har i).trans (B.range_core (e i)), fun i j hij => ?_, ?_⟩
  · show Disjoint (range (a i)) (range (a j))
    rw [har, har]
    exact hB.1 hij
  · simp only [har]
    exact hB.2.isPreconnected

/-- Circles of a middle surface read on a diffeomorphic surface are a system off every set which
they miss. -/
theorem isSystem_pullback {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [T2Space X]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [T2Space S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {n : ℕ} {a : Fin n → Circle → X}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j)))
    (hpre : IsPreconnected (⋃ i, range (a i))ᶜ) {P : Set S}
    (hP : ∀ i, Disjoint (range (a i)) (Φ '' P)) : IsSystem P fun i => Φ.symm ∘ a i := by
  have hinj : Injective ⇑Φ.symm := Φ.symm.injective
  refine ⟨fun i => Diag.isSmoothEmbedding_diffeomorph_comp Φ.symm (ha i), fun i j hij => ?_,
    fun i => ?_, ?_⟩
  · simp only [range_comp]
    exact disjoint_image_of_injective hinj (hd hij)
  · rw [range_comp]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ h
    exact disjoint_left.1 (hP i) hy ⟨_, h, Φ.apply_symm_apply y⟩
  · simp only [range_comp, ← image_iUnion]
    rw [← image_compl_eq (f := ⇑Φ.symm) Φ.symm.bijective]
    exact hpre.image _ Φ.symm.continuous.continuousOn

/-- A smoothly embedded Riemann surface onto the frontier of a low side is the middle surface. -/
theorem exists_diffeomorph_middle (m : H.MiddleSurface) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {e : S → M.carrier}
    (he : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ e) (hr : range e = frontier m.lowSide) :
    ∃ Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ m.surface.carrier, ∀ x, m.collar (Φ x, 0) = e x := by
  have hlev : ∀ x, ∃ y, m.collar (y, 0) = e x := fun x => by
    obtain ⟨⟨y, t⟩, ⟨-, rfl : t = 0⟩, h⟩ :=
      (hr.trans m.closure_lowSide.1).subset (mem_range_self x)
    exact ⟨y, h⟩
  have hsur : ∀ y, ∃ x, e x = m.collar (y, 0) := fun y =>
    (hr.trans m.closure_lowSide.1).ge ⟨(y, 0), ⟨trivial, rfl⟩, rfl⟩
  choose p hp using hlev
  choose q hq using hsur
  have hpf : p = Prod.fst ∘ m.coords ∘ e := funext fun x => by simp [← hp]
  exact ⟨{
    toFun := p
    invFun := q
    left_inv := fun x => he.isEmbedding.injective ((hq _).trans (hp x))
    right_inv := fun y => congrArg Prod.fst (m.injective ((hp _).trans (hq y)))
    contMDiff_toFun := fun x => hpf ▸ contMDiffAt_fst.comp x
      ((m.contMDiffAt_coords ⟨_, hp x⟩).comp x (he.contMDiff x))
    contMDiff_invFun := contMDiff_of_smoothEmbedding_comp he
      ((funext hq : e ∘ q = fun y => m.collar (y, 0)).symm ▸
        m.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)) }, hp⟩

/-- An admissible diagram of positive genus is placed at the low side of a node which carries a
knot. -/
theorem exists_isKnotPlaced_lowSide (N : SplittingNode M) {K : Circle → M.carrier}
    (hc : N.flow.toLinearZeroFlow.CarriesKnot K) (hg : 0 < N.genus) :
    ∃ (Q : PointedDiagram) (y : Set Q.Surface) (e : Q.Surface → M.carrier),
      IsKnotPlaced Q y K N.middle.lowSide e ∧ Q.IsAdmissible := by
  obtain ⟨S, iT, iC, iR, iN, e, hS, hemb, hsm, himm, hrng, hor⟩ :=
    exists_surface (U := N.middle.lowSide) (N := N) Relation.ReflTransGen.refl
  have : T2Space S := hemb.t2Space
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨H, m⟩ := N
  simp only [SplittingNode.genus] at hS hg
  obtain ⟨Φ, hΦe⟩ := exists_diffeomorph_middle m
    (Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hsm hemb.injective himm) hrng
  obtain rfl : (fun p => m.collar (Φ p, 0)) = e := funext hΦe
  set g := (H.zeros 1).card with hgdef
  let e₁ : Fin g ≃ H.zeros 1 := (H.zeros 1).equivFin.symm
  let e₂ : Fin g ≃ H.reverse.zeros 1 :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans ((congrArg Finset.card
      (H.toLinearZeroFlow.reverse_zeros (show 1 ≤ 3 by omega))).trans m.card_zeros_two))).symm
  obtain ⟨a, ha, har, had, hap⟩ := exists_coreSystem m e₁
  obtain ⟨b, hb, hbr, hbd, hbp⟩ := exists_coreSystem m.reverse e₂
  set ι : S → M.carrier := fun p => m.collar (Φ p, 0) with hι
  set w : S := Φ.symm (m.upperFoot K)
  set z : S := Φ.symm (m.lowerFoot K)
  have hΦP : Φ '' {w, z} = {m.upperFoot K, m.lowerFoot K} := by
    rw [image_pair, Φ.apply_symm_apply, Φ.apply_symm_apply]
  have hA : IsSystem ({w, z} : Set S) fun i => Φ.symm ∘ a i :=
    isSystem_pullback Φ ha had hap fun i => disjoint_left.2 fun y hy hy' =>
      m.notMem_comingFrom_of_eq_foot hc (by rw [hΦP] at hy'; exact hy') (e₁ i).2 (har i ▸ hy)
  have hB : IsSystem ({w, z} : Set S) fun i => Φ.symm ∘ b i :=
    isSystem_pullback Φ hb hbd hbp fun i => disjoint_left.2 fun y hy hy' =>
      m.notMem_reverse_comingFrom_of_eq_foot hc (by rw [hΦP] at hy'; exact hy') (e₂ i).2
        (hbr i ▸ hy)
  obtain ⟨β, hβ, hiso, hadm⟩ := exists_isSmoothCircleIsotopy_admissible
    (finite_singleton z |>.insert w) (mem_insert w _) (α := fun _ : Unit => fun i => Φ.symm ∘ a i)
    (fun _ => hA) hB
  obtain ⟨hcr, hadm', -⟩ := hadm ()
  have hoff : ∀ {c : Fin g → Circle → S}, IsSystem ({w, z} : Set S) c → w ∉ ⋃ i, range (c i) :=
    fun h hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (h.disjoint_avoid i) hi (mem_insert w _)
  have hcomp : ∀ {c : Fin g → Circle → S}, IsSystem ({w, z} : Set S) c →
      ∀ p ∉ ⋃ i, range (c i), ∃! j : Fin 1,
        (fun _ => w) j ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p := fun h p hp =>
    ⟨0, h.isPreconnected_compl.subset_connectedComponentIn hp subset_rfl (hoff h),
      fun j _ => Subsingleton.elim j 0⟩
  let Q : PointedDiagram :=
    { genus := g
      k := 1
      d := g
      d_add_one := rfl
      d_pos := hg
      Surface := S
      isOfType := hS
      lower := fun i => Φ.symm ∘ a i
      upper := β
      w := fun _ => w
      lower_isSmoothEmbedding := hA.isSmoothEmbedding
      upper_isSmoothEmbedding := hβ.isSmoothEmbedding
      lower_disjoint := hA.disjoint
      upper_disjoint := hβ.disjoint
      transverse := hcr
      w_injective := fun i j _ => Subsingleton.elim i j
      w_notMem := fun _ hm => hm.elim (hoff hA) (hoff hβ)
      lower_component := hcomp hA
      upper_component := hcomp hβ }
  have hwz : range Q.w ∪ ({z} : Set S) = {w, z} := by
    show range (fun _ : Fin 1 => w) ∪ {z} = {w, z}
    rw [range_const, singleton_union]
  have hcl : closure m.reverse.lowSide = m.lowSideᶜ := by
    rw [← Bridge.sideBelow_zero, ← Bridge.reverse_sideBelow_zero, neg_zero]
  have hrev : range (fun u : Circle => K (-u)) = range K :=
    (Equiv.neg Circle).surjective.range_comp K
  have hlow : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ closure m.lowSide \ range K ∧ ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle),
        (ζ : ℂ) = u → F ζ = ι ((Φ.symm ∘ a i) u) := fun i => by
    obtain ⟨F, hF, hFc⟩ := exists_disc_comingFrom m hc (e₁ i).2
      (ha i).isEmbedding.continuous (har i).le
    exact ⟨F, hF, fun ζ u h => (hFc ζ u h).trans (by
      simp only [hι, comp_apply, Diffeomorph.apply_symm_apply])⟩
  have hup : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier),
      range F ⊆ m.lowSideᶜ \ range K ∧ ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle),
        (ζ : ℂ) = u → F ζ = ι ((Φ.symm ∘ b i) u) := fun i => by
    obtain ⟨F, hF, hFc⟩ := exists_disc_comingFrom m.reverse hc.reverse (e₂ i).2
      (hb i).isEmbedding.continuous (hbr i).le
    rw [hrev, hcl] at hF
    refine ⟨F, hF, fun ζ u h => (hFc ζ u h).trans ?_⟩
    show m.reverse.collar (b i u, 0) = m.collar (Φ (Φ.symm (b i u)), 0)
    refine (m.reverse_collar (b i u) 0).trans ?_
    rw [neg_zero]
    exact congrArg (fun y => m.collar (y, (0 : ℝ))) (Φ.apply_symm_apply (b i u)).symm
  have hfeet : range K ∩ frontier m.lowSide = ι '' {w, z} := by
    rw [range_inter_frontier_lowSide m hc, ← hΦP, image_image]
  refine ⟨Q, ({z} : Set S), ι, ⟨⟨hemb, hsm, himm, hrng, hor, hlow, fun j => ?_⟩, rfl,
    subsingleton_singleton, fun _ => ?_, ?_, ?_⟩, ?_⟩
  · refine exists_disc_of_isSmoothCircleIsotopy hemb (avoid := ({w, z} : Set S))
      (fun x hx => ?_) (fun i => (hB.isSmoothEmbedding i).isEmbedding)
      (fun i => (hβ.isSmoothEmbedding i).isEmbedding.continuous) hiso hup j
    have hmem : ι x ∈ frontier m.lowSide := hrng ▸ mem_range_self x
    rw [m.isOpen_lowSide.frontier_eq] at hmem
    refine ⟨hmem.2, fun hK => hx ?_⟩
    exact hemb.injective.mem_set_image.1
      (hfeet ▸ ⟨hK, hrng ▸ mem_range_self x⟩ : ι x ∈ ι '' {w, z})
  · show CrossesOut K m.lowSide (m.collar (Φ w, 0))
    rw [Φ.apply_symm_apply]
    exact crossesOut_upperFoot m hc
  · intro x hx
    show CrossesIn K m.lowSide (m.collar (Φ x, 0))
    rw [show x = z from hx, Φ.apply_symm_apply]
    exact crossesIn_lowerFoot m hc
  · rw [hwz]; exact hfeet
  · show Manifold3.IsAdmissibleDiagram (univ : Set S) (fun i => Φ.symm ∘ a i) β
      (range fun _ : Fin 1 => w)
    rw [range_const]
    exact hadm'

end FloerAnalysis.MOV

end
