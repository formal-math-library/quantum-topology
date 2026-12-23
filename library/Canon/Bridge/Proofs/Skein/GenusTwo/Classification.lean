/-
Standard systems of six curves are carried onto the six curves of the standard surface.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.Model
import Canon.Bridge.Proofs.Surface.GenusTwo.OffChain
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transversality
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.DAHA.GenusTwo.Curves
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass
import Canon.Lemmas.Skein.EvenTransfer
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Skein.CurveClass
import Canon.Surface.Wajnryb.Proofs.ChainsCarry

/-!
# Standard systems of six curves of a surface of genus two

Four curves of a standard system form a full chain, so an orientation-preserving homeomorphism
carries those of the standard surface onto them, and it is isotopic to a diffeomorphism.  Each of
the other two curves crosses one end of a chain of four of the curves and misses the rest, so it
is determined up to free homotopy.  Hence the skein algebra of the surface is that of the standard
surface, the classes of the six curves corresponding.

## Main results

* `Skein.curveClass_range_eq_of_loopHomotopic`: freely homotopic curves have one class;
* `GenusTwoDAHA.IsStandardLoopSystem.exists_algEquiv_model`: the isomorphism.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]

/-- Simple closed curves which are freely homotopic up to direction have the same class in the
skein algebra of an oriented surface. -/
theorem curveClass_range_eq_of_loopHomotopic (o : Manifold.Orientation (𝓡 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {γ δ : Canon.SimpleClosedCurve (𝓡 2) S} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (h : Surface.LoopHomotopic γ.toFun fun s => δ (ε * s)) :
    curveClass o R A γ.range = curveClass o R A δ.range := by
  obtain ⟨M, _, _, _, o', Φ, hΦ⟩ := Manifold.exists_overHalfSpace (m := 2)
    finrank_euclideanSpace_fin o
  have : T2Space M := Φ.toHomeomorph.t2Space
  have hM : ∀ p : M, (𝓡∂ 2).IsInteriorPoint p := fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint
  have hsys : ∀ a : Canon.SimpleClosedCurve (𝓡 2) S,
      Surface.IsCurveSystem fun (_ : Fin 1) t => Φ (a t) := fun a =>
    ⟨fun _ => Φ.contMDiff.comp a.contMDiff_toFun, fun _ t => congrArg Φ (a.periodic t),
      fun _ t h0 => a.immersion t (by
        rw [show (fun t => Φ (a t)) = Φ ∘ a.toFun from rfl,
          mfderiv_comp t (Φ.mdifferentiable (by simp) _)
            (a.contMDiff_toFun.mdifferentiableAt (by simp))] at h0
        exact (Φ.mfderivToContinuousLinearEquiv (by simp) (a t)).injective
          ((DFunLike.congr_fun h0 (1 : ℝ)).trans
            (map_zero (Φ.mfderivToContinuousLinearEquiv (by simp) (a t))).symm)),
      fun i j t t' he => ⟨Subsingleton.elim i j, a.injective_mod t t' (Φ.injective he)⟩,
      fun _ t => hM _⟩
  have key := curveClass_iUnion_range_eq_of_equiv_loopHomotopic o' R A (hsys γ) (hsys δ)
    (Equiv.refl _) (ε := fun _ => ε) (fun _ => hε) fun _ => h.comp Φ.continuous
  apply (SkeinAlgebra.mapAlgEquiv (R := R) (A := A) Φ hΦ).injective
  rw [SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ hΦ
      (fun _ => BoundarylessManifold.isInteriorPoint),
    SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint Φ hΦ
      (fun _ => BoundarylessManifold.isInteriorPoint)]
  change curveClass o' R A (Φ '' range γ.toFun) = curveClass o' R A (Φ '' range δ.toFun)
  simpa [iUnion_const, range_comp' Φ] using key

end Skein

namespace GenusTwoDAHA

open Surface (LoopHomotopic CrossOnce)
open Canon.StandardSurface (modelLoop)

/-- The pairs of labels of curves that cross once. -/
private def Meets : Loop → Loop → Prop
  | .A i, .B k => i ≠ k
  | .B k, .A i => i ≠ k
  | _, _ => False

private instance : DecidableRel Meets := fun a b => by
  cases a <;> cases b <;> unfold Meets <;> infer_instance

/-- Four labels in a chain. -/
private def IsChain (L : Fin 4 → Loop) : Prop :=
  Injective L ∧ ∀ i j : Fin 4, (i : ℕ) < j → (Meets (L i) (L j) ↔ (j : ℕ) = i + 1)

private theorem model_cross {a b : Loop} (h : Meets a b) :
    (modelLoop a).IsTransverse (modelLoop b) ∧ ((modelLoop a).range ∩ (modelLoop b).range).ncard = 1 := by
  rcases a with i | i <;> rcases b with k | k <;> simp only [Meets] at h
  · obtain ⟨ht, h1⟩ := (Canon.StandardSurface.crossing_meridians_upperCircle i).2 k (Ne.symm h)
    exact ⟨ht.symm, by rwa [inter_comm]⟩
  · exact (Canon.StandardSurface.crossing_meridians_upperCircle k).2 i (Ne.symm h)

private theorem model_crossOnce {a b : Loop} (h : Meets a b) :
    CrossOnce (modelLoop a).range (modelLoop b).range :=
  Surface.Transversality.crossOnce_of_isTransverse (Canon.StandardCollar.orientation 2)
    (model_cross h).1 (model_cross h).2

private theorem model_disjoint {a b : Loop} (hab : a ≠ b) (h : ¬Meets a b) :
    Disjoint (modelLoop a).range (modelLoop b).range := by
  rcases a with i | i <;> rcases b with k | k <;> simp only [Meets, not_not] at h
  · exact Canon.StandardSurface.disjoint_meridian fun h => hab (congrArg Loop.A h)
  · exact h ▸ (Canon.StandardSurface.crossing_meridians_upperCircle i).1
  · exact h ▸ (Canon.StandardSurface.crossing_meridians_upperCircle k).1.symm
  · exact Canon.StandardSurface.disjoint_upperCircle fun h => hab (congrArg Loop.B h)

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {Sg : Surface.ClosedOriented S 2} {C : Loop → Set S}

private theorem crossOnce_of_meets (hC : IsStandardLoopSystem Sg C) {a b : Loop}
    (h : Meets a b) : CrossOnce (C a) (C b) := by
  rcases a with i | i <;> rcases b with k | k <;> simp only [Meets] at h
  · exact hC.crossOnce i k h
  · exact (hC.crossOnce k i h).symm

private theorem isSimpleClosedCurve_of_isStandard (hC : IsStandardLoopSystem Sg C) (l : Loop) :
    Surface.IsSimpleClosedCurve (C l) := by
  obtain ⟨c, hc, hinj, -, hr⟩ := hC.isSmoothLoop l
  exact ⟨c, (hc.continuous.isClosedEmbedding hinj).isEmbedding, hr⟩

private theorem disjoint_of_not_meets (hC : IsStandardLoopSystem Sg C) {a b : Loop}
    (hab : a ≠ b) (h : ¬Meets a b) : Disjoint (C a) (C b) := by
  rcases a with i | i <;> rcases b with k | k <;> simp only [Meets, not_not] at h
  · exact hC.disjointA fun h => hab (congrArg Loop.A h)
  · exact h ▸ hC.disjointAB i
  · exact h ▸ (hC.disjointAB k).symm
  · exact hC.disjointB fun h => hab (congrArg Loop.B h)

/-- Four labels in a chain give a chain of curves. -/
private theorem isCurveChain {X : Type*} [TopologicalSpace X] {D : Loop → Set X}
    (hD : ∀ l, Surface.IsSimpleClosedCurve (D l))
    (hx : ∀ a b, Meets a b → CrossOnce (D a) (D b))
    (hd : ∀ a b, a ≠ b → ¬Meets a b → Disjoint (D a) (D b)) {L : Fin 4 → Loop} (hL : IsChain L) :
    Surface.IsCurveChain fun i : Fin (2 * 2) => D (L (Fin.ofNat 4 ((i : ℕ) + 1 - 1))) := by
  have e : ∀ i : Fin (2 * 2), Fin.ofNat 4 ((i : ℕ) + 1 - 1) = (i : Fin 4) := fun i => by
    fin_cases i <;> rfl
  simp only [e]
  refine ⟨fun i => hD _, fun i j hij => ?_, fun i j hij => ?_⟩
  · exact hx _ _ ((hL.2 i j (by omega)).2 hij)
  · exact hd _ _ (hL.1.ne (Fin.ne_of_val_ne (by omega)))
      fun h => absurd ((hL.2 i j (by omega)).1 h) (by omega)

omit [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- The images of a loop under isotopic homeomorphisms are freely homotopic. -/
private theorem loopHomotopic_of_areIsotopic {X : Type*} [TopologicalSpace X] {h f : X ≃ₜ S}
    (hhf : Canon.AreIsotopic h f) {γ : ℝ → X} (hγ : Continuous γ) (hγp : Periodic γ 1) :
    LoopHomotopic (f ∘ γ) (h ∘ γ) := by
  obtain ⟨F, hF1, hF0, hF1'⟩ := hhf
  refine LoopHomotopic.symm ⟨fun p => (F (projIcc (0 : ℝ) 1 zero_le_one p.1, γ p.2)).2,
    (continuous_snd.comp F.continuous).comp
      ((continuous_projIcc.comp continuous_fst).prodMk (hγ.comp continuous_snd)),
    fun t => ?_, fun t => ?_, fun u t => ?_⟩
  · simp only [show projIcc (0 : ℝ) 1 zero_le_one 0 = 0 from projIcc_left _, hF0, comp_apply]
  · simp only [show projIcc (0 : ℝ) 1 zero_le_one 1 = 1 from projIcc_right _, hF1', comp_apply]
  · simp only [hγp t]

/-- A diffeomorphism isotopic to an orientation-preserving homeomorphism preserves the
orientation. -/
private theorem preserves_of_areIsotopic {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {o : Manifold.Orientation (𝓡 2) X} {o' : Manifold.Orientation (𝓡 2) S} {h : X ≃ₜ S}
    {f : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ S} (hh : o.HomeomorphPreserves o' h)
    (hhf : Canon.AreIsotopic h f.toHomeomorph) : o.Preserves o' f := by
  obtain ⟨F, hF1, hF0, hF1'⟩ := hhf
  have hsymm : ∀ p, (F.symm p).1 = p.1 := fun p => by
    conv_rhs => rw [← F.apply_symm_apply p, hF1]
  let G : I → S ≃ₜ S := fun t =>
    { toFun := fun y => (F (t, h.symm y)).2
      invFun := fun y => h (F.symm (t, y)).2
      left_inv := fun y => by
        have e : (t, (F (t, h.symm y)).2) = F (t, h.symm y) := Prod.ext (hF1 (t, h.symm y)).symm rfl
        simp only [e, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
      right_inv := fun y => by
        have e : (t, (F.symm (t, y)).2) = F.symm (t, y) := Prod.ext (hsymm (t, y)).symm rfl
        simp only [Homeomorph.symm_apply_apply, e, Homeomorph.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hG : o'.HomeomorphPreserves o' (G 1) :=
    Manifold.Orientation.homeomorphPreserves_of_family (F := G)
      (show Continuous fun p : I × S => (F (p.1, h.symm p.2)).2 by fun_prop)
      (Homeomorph.ext fun y => by simp [G, hF0])
  have hc := hh.trans_of_isInteriorPoint hG fun x _ => BoundarylessManifold.isInteriorPoint
  have e : h.trans (G 1) = f.toHomeomorph := Homeomorph.ext fun x => by simp [G, hF1']
  rw [e] at hc
  exact (o.preserves_toOther_iff o' f).1 fun x =>
    ((o.homeomorphPreserves_toOther_iff o' f.toHomeomorph).2 hc).preservesOrientation
      (f.mdifferentiable (by simp) x) (f.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- **The standard systems are the images of the standard one.** An orientation-preserving
diffeomorphism carries each of the six curves of the standard surface to a curve freely homotopic
to the one of the system with its label. -/
theorem IsStandardLoopSystem.exists_diffeomorph_model (hC : IsStandardLoopSystem Sg C) :
    ∃ Φ : Canon.HandlebodyProfile.Surface 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S,
      (Manifold.Orientation.ofOther (Canon.StandardCollar.orientation 2)).Preserves
        Sg.orientation Φ ∧
      ∀ l, ∃ (δ : Canon.SimpleClosedCurve (𝓡 2) S) (ε : ℝ), δ.range = C l ∧ (ε = 1 ∨ ε = -1) ∧
        LoopHomotopic (Φ ∘ (modelLoop l).toFun) fun s => δ (ε * s) := by
  choose γ hγ using fun l => (hC.isSmoothLoop l).exists_simpleClosedCurve
  obtain ⟨T, Ψ, -, hT⟩ := Sg.exists_model_other
  obtain ⟨D, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
  let Sg₀ : Surface.ClosedOriented (Canon.HandlebodyProfile.Surface 2) 2 :=
    ⟨Manifold.Orientation.ofOther (Canon.StandardCollar.orientation 2),
      Sg.isOfType.of_homeomorph (Ψ.toHomeomorph.trans D.toHomeomorph)⟩
  have := Sg₀.isOfType.compactSpace
  let chain : Fin 4 → Loop := ![.A 0, .B 2, .A 1, .B 0]
  have hchain : IsChain chain := by refine ⟨by decide, ?_⟩; decide
  have hchain' : IsChain (chain ∘ Fin.rev) := by refine ⟨by decide, ?_⟩; decide
  obtain ⟨h, hh, him⟩ := Sg₀.exists_homeomorph_chain Sg one_le_two
    (c := fun n => (modelLoop (chain (Fin.ofNat 4 (n - 1)))).range)
    (c' := fun n => C (chain (Fin.ofNat 4 (n - 1))))
    (isCurveChain (D := fun l => (modelLoop l).range) (fun l => (modelLoop l).isSimpleClosedCurve_range)
      (fun _ _ => model_crossOnce) (fun _ _ => model_disjoint) hchain)
    (isCurveChain (D := C) (fun l => (isSimpleClosedCurve_of_isStandard hC l))
      (fun _ _ => crossOnce_of_meets hC) (fun _ _ => disjoint_of_not_meets hC) hchain)
  obtain ⟨f, hf⟩ := Canon.exists_diffeomorph_areIsotopic h
  have himg : ∀ i : Fin 4, h '' (modelLoop (chain i)).range = C (chain i) := fun i => by
    have := him (i + 1) (by omega) (by omega)
    rwa [show Fin.ofNat 4 ((i : ℕ) + 1 - 1) = i by fin_cases i <;> rfl] at this
  refine ⟨f, preserves_of_areIsotopic hh hf, fun l => ⟨γ l, ?_⟩⟩
  have hfh := loopHomotopic_of_areIsotopic hf (modelLoop l).contMDiff_toFun.continuous (modelLoop l).periodic
  suffices ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic (h ∘ (modelLoop l).toFun) fun s => γ l (ε * s) by
    obtain ⟨ε, hε, hl⟩ := this
    exact ⟨ε, hγ l, hε, hfh.trans hl⟩
  by_cases hl : ∃ i, chain i = l
  · obtain ⟨i, rfl⟩ := hl
    refine LoopHomotopic.of_range_subset_range
      (h.continuous.comp (modelLoop _).contMDiff_toFun.continuous)
      (fun t => congrArg h ((modelLoop _).periodic t))
      (fun t t' e => (modelLoop _).injective_mod t t' (h.injective e))
      (γ _).contMDiff_toFun.continuous (γ _).periodic (γ _).injective_mod ?_
    rw [range_comp]
    exact ((himg i).trans (hγ (chain i)).symm).subset
  -- the other two curves, pulled back to the standard surface
  obtain ⟨L, hL, hLchain, hl0, hlx⟩ : ∃ L : Fin 4 → Loop, IsChain L ∧
      (∀ i, ∃ j, chain j = L i) ∧ Meets (L 0) l ∧ ∀ i : Fin 4, i ≠ 0 → ¬Meets (L i) l := by
    rcases l with k | k <;> fin_cases k
    · exact absurd ⟨0, rfl⟩ hl
    · exact absurd ⟨2, rfl⟩ hl
    · exact ⟨_, hchain', fun i => ⟨_, rfl⟩, by decide, by decide⟩
    · exact absurd ⟨3, rfl⟩ hl
    · exact ⟨_, hchain, fun i => ⟨_, rfl⟩, by decide, by decide⟩
    · exact absurd ⟨1, rfl⟩ hl
  have hne : ∀ i, L i ≠ l := fun i e => hl ((hLchain i).imp fun _ hj => hj.trans e)
  have himgL : ∀ i, h '' (modelLoop (L i)).range = C (L i) := fun i => by
    obtain ⟨j, hj⟩ := hLchain i
    exact hj ▸ himg j
  let c : ℕ → Canon.SimpleClosedCurve (𝓡 2) (Canon.HandlebodyProfile.Surface 2) :=
    fun n => modelLoop (L (Fin.ofNat 4 (n - 1)))
  have hval : ∀ n, 1 ≤ n → n ≤ 4 → (Fin.ofNat 4 (n - 1) : Fin 4).val = n - 1 := fun n h1 h4 =>
    Nat.mod_eq_of_lt (by omega)
  have hc : Canon.IsTransverseChain c (2 * 2) := by
    have hlink : ∀ i, 1 ≤ i → i + 1 ≤ 4 → Meets (L (Fin.ofNat 4 (i - 1))) (L (Fin.ofNat 4 i)) := by
      intro i h1 hi
      have h2 := hval (i + 1) (by omega) hi
      rw [Nat.add_sub_cancel] at h2
      refine (hL.2 _ _ ?_).2 ?_ <;> rw [hval i h1 (by omega), h2] <;> omega
    refine ⟨fun i h1 hi => ?_, fun i h1 hi => ?_, fun i j h1 hij hj => ?_⟩
    · exact (model_cross (hlink i h1 hi)).1
    · exact (model_cross (hlink i h1 hi)).2
    · have hlt : (Fin.ofNat 4 (i - 1) : Fin 4).val < (Fin.ofNat 4 (j - 1) : Fin 4).val := by
        rw [hval i h1 (by omega), hval j (by omega) hj]; omega
      refine model_disjoint (hL.1.ne (Fin.ne_of_val_ne hlt.ne)) fun hm => ?_
      have := (hL.2 _ _ hlt).1 hm
      rw [hval i h1 (by omega), hval j (by omega) hj] at this
      omega
  let β : ℝ → Canon.HandlebodyProfile.Surface 2 := fun t => h.symm (γ l t)
  have hrβ : range β = h.symm '' C l := by rw [← hγ l]; exact range_comp h.symm (γ l).toFun
  have hcross : CrossOnce (c 1).range (range β) := by
    have := (crossOnce_of_meets hC hl0).image h.symm.isOpenEmbedding
    rw [← himgL, ← hrβ] at this
    simpa [image_image, c] using this
  have hoff : ∀ i, 2 ≤ i → i ≤ 2 * 2 → Disjoint (range β) (c i).range := fun i h2 hi => by
    have hi0 : (Fin.ofNat 4 (i - 1) : Fin 4) ≠ 0 := fun e => by
      have := hval i (by omega) hi
      rw [e] at this
      simp at this
      omega
    have e : h.symm '' (h '' (c i).range) = (c i).range := by simp [image_image]
    rw [hrβ, ← e]
    refine disjoint_image_of_injective h.symm.injective ?_
    show Disjoint (C l) (h '' (modelLoop (L (Fin.ofNat 4 (i - 1)))).range)
    rw [himgL]
    exact (disjoint_of_not_meets hC (hne _) (hlx _ hi0)).symm
  have hconn : ConnectedSpace (Canon.StandardCollar.surface 2).carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface 2))
  obtain ⟨ε, hε, hhom⟩ := Canon.IsTransverseChain.exists_sign_loopHomotopic_of_cross_first
    (S := Canon.StandardCollar.surface 2) (c := c) hc one_le_two
    (Canon.StandardSurface.homTwoCard_surface 2)
    (modelLoop l).contMDiff_toFun.continuous (modelLoop l).periodic (modelLoop l).injective_mod
    (model_crossOnce hl0)
    (fun i h2 hi => by
      have hi0 : (Fin.ofNat 4 (i - 1) : Fin 4) ≠ 0 := fun e => by
        have := hval i (by omega) hi
        rw [e] at this
        simp at this
        omega
      exact (model_disjoint (hne _) (hlx _ hi0)).symm)
    (h.symm.continuous.comp (γ l).contMDiff_toFun.continuous)
    (fun t => congrArg h.symm ((γ l).periodic t))
    (fun s t e => (γ l).injective_mod s t (h.symm.injective e)) hcross hoff
  refine ⟨ε, hε, ?_⟩
  have e : (h ∘ fun s => β (ε * s)) = fun s => γ l (ε * s) :=
    funext fun s => h.apply_symm_apply _
  exact e ▸ hhom.comp h.continuous

/-- **The skein algebra of a surface with a standard system is that of the standard surface**,
the classes of the six curves corresponding. -/
theorem IsStandardLoopSystem.exists_algEquiv_model (hC : IsStandardLoopSystem Sg C) (R : Type*)
    [CommRing R] (A : Rˣ) :
    ∃ Φ : Skein.SkeinModule (Skein.thickenedOrientation
          (Manifold.Orientation.ofOther (Canon.StandardCollar.orientation 2))) R A ≃ₐ[R]
        Skein.SkeinModule (Skein.thickenedOrientation Sg.orientation) R A,
      ∀ l, Φ (Skein.curveClass _ R A (modelLoop l).range) =
        Skein.curveClass Sg.orientation R A (C l) := by
  obtain ⟨f, hf, hl⟩ := hC.exists_diffeomorph_model
  refine ⟨Skein.SkeinAlgebra.mapAlgEquiv f hf, fun l => ?_⟩
  obtain ⟨δ, ε, hδ, hε, hhom⟩ := hl l
  rw [Skein.SkeinAlgebra.mapAlgEquiv_curveClass_of_forall_isInteriorPoint f hf
      (fun _ => BoundarylessManifold.isInteriorPoint), ← hδ,
    ← Canon.SimpleClosedCurve.range_mapDiffeomorph]
  exact Skein.curveClass_range_eq_of_loopHomotopic Sg.orientation R A hε hhom

end GenusTwoDAHA
