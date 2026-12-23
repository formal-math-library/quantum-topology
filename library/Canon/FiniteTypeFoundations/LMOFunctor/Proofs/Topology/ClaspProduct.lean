/-
The exterior of a row of clasps is the product of the surface exchanging meridians and parallels;
stacks present composites.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Composite.ProductExterior
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.SurfaceIsotopy
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Exterior
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Loops

/-!
# The product exterior of a row of clasps

The exterior of a row of clasps is `F_g × [-1, 1]` between the evident parametrisations of its dug
faces, once that of the bottom is changed by a homeomorphism exchanging the meridian and the
parallel of each handle.

Route: the exterior is a product up to some homeomorphism of the surface fixing the rim
(`exists_claspExteriorProduct`); read on the surface through the product, the based loops of the
two faces (`Clasp.mk_alphaLoop`, `Clasp.mk_betaLoop`) show that this homeomorphism and the
exchanging one differ by one fixing the loops, which is isotopic to the identity relative to the
rim (`exists_isotopy_rim`).

## Main results

* `FiniteTypeFoundations.exists_claspProduct`, `FiniteTypeFoundations.stackPresents`.
-/

open Set Topology
open scoped unitInterval
open FundamentalGroup

noncomputable section

namespace FiniteTypeFoundations

open Clasp

/-- An evident parametrisation of a dug face is determined on the flat part and the tubes, hence
is injective with image that face. -/
theorem BottomTopTangle.IsFaceArcs.injective_and_range {g f n : ℕ} {T : BottomTopTangle g f}
    {top : Bool} {a : Fin n → ArcIndex g f} {τ : I ≃ₜ I} (h : T.IsFaceArcs top a τ)
    {D : C(standardSurface n, T.exterior)}
    (hf : ∀ x ∈ flatPart n, (D x : T.carrier) = T.param (faceUnder top x))
    (ht : ∀ j t ζ, (D (handleTube n (j, t, ζ)) : T.carrier) =
      T.tube (a j) (BottomTopTangle.sideParam (τ t) ζ)) :
    Function.Injective D ∧ range (fun x => (D x : T.carrier)) = T.dugFace top := by
  obtain ⟨D', hinj, hf', ht', -, hr⟩ := h.exists_map T
  obtain rfl : D = D' := ContinuousMap.ext fun x => Subtype.ext (by
    rcases (range_handleTube_union_flatPart n).symm.subset (mem_univ x) with ⟨⟨j, t, ζ⟩, rfl⟩ | hx
    · rw [ht, ht']
    · rw [hf x hx, hf' x hx])
  exact ⟨hinj, hr⟩

/-- Read through a retraction sending the conjugating path to a point, a conjugate loop is the
loop. -/
theorem homotopic_of_conj {F E : Type*} [TopologicalSpace F] [TopologicalSpace E] (pr : C(E, F))
    {Dt Db : C(F, E)} {k : F ≃ₜ F} (hDt : ∀ x, pr (Dt x) = x) (hDb : ∀ x, pr (Db x) = k x) {b : F}
    (hb : k b = b) {V : Path (Dt b) (Db b)} (hV : ∀ t, pr (V t) = b) {α R : Path b b}
    (h : Path.Homotopic.Quotient.mk (α.map Dt.continuous) =
      ((Path.Homotopic.Quotient.mk V).trans (Path.Homotopic.Quotient.mk
        (R.map Db.continuous))).trans (Path.Homotopic.Quotient.mk V).symm) :
    α.Homotopic (pushedPath k R hb hb) := by
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq] at h
  have h' := (h.map pr).pathCast (hDt b).symm (hDt b).symm
  have e₁ : ((α.map Dt.continuous).map pr.continuous).cast (hDt b).symm (hDt b).symm = α :=
    Path.ext (funext fun t => hDt (α t))
  have e₂ : ((((V.trans (R.map Db.continuous))).trans V.symm).map pr.continuous).cast
      (hDt b).symm (hDt b).symm =
        ((Path.refl b).trans (pushedPath k R hb hb)).trans (Path.refl b).symm := by
    refine Path.ext (funext fun t => ?_)
    show pr (((V.trans (R.map Db.continuous)).trans V.symm) t) = _
    simp only [Path.trans_apply]
    split_ifs
    · exact hV _
    · exact hDb _
    · exact hV _
  rw [e₁, e₂] at h'
  refine h'.trans (Path.Homotopic.Quotient.eq.1 ?_)
  rw [Path.refl_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

/-- **The exterior of a row of clasps is the product of `F_g` with an interval**, by its evident
map on the top and on the bottom by its evident map after an exchange of meridians and
parallels. -/
theorem exists_claspProduct (g : ℕ) : ∃ H : standardSurface g ≃ₜ standardSurface g,
    (∀ x ∈ flatPart g, max |(x : Space) 0| |(x : Space) 1| = 1 → H x = x) ∧
    H (surfaceBasepoint g) = surfaceBasepoint g ∧
    (∀ i : Fin g,
      (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
        (∀ s, P s = H (alphaLoop i s)) → P.Homotopic
          (((footApproach i false).trans (handleParallel i).symm).trans
            (footApproach i true).symm)) ∧
      (∀ P : Path (surfaceBasepoint g) (surfaceBasepoint g),
        (∀ s, P s = H (betaLoop i s)) → P.Homotopic
          (((footApproach i true).trans (footCircleRight i)).trans
            (footApproach i true).symm))) ∧
    ∀ Dt Db : C(standardSurface g, (claspBottomTop g).exterior),
      (∀ x ∈ flatPart g, (Dt x : (claspBottomTop g).carrier) =
        (claspBottomTop g).param (faceUnder true x)) →
      (∀ k t ζ, (Dt (handleTube g (k, t, ζ)) : (claspBottomTop g).carrier) =
        (claspBottomTop g).tube (.inl k) (BottomTopTangle.sideParam (σ t) ζ)) →
      (∀ x ∈ flatPart g, (Db x : (claspBottomTop g).carrier) =
        (claspBottomTop g).param (faceUnder false x)) →
      (∀ k t ζ, (Db (handleTube g (k, t, ζ)) : (claspBottomTop g).carrier) =
        (claspBottomTop g).tube (.inr k) (BottomTopTangle.sideParam t ζ)) →
      ∃ Ψ : C((Cobordism.identity g).carrier, (claspBottomTop g).carrier),
        IsEmbedding Ψ ∧ range Ψ = (claspBottomTop g).exterior ∧
        (∀ x, Ψ ((Cobordism.identity g).top x) = Dt x) ∧
        (∀ x, Ψ ((Cobordism.identity g).bottom x) = Db (H x)) ∧
        ∀ p, Ψ ((Cobordism.identity g).side p) = (claspBottomTop g).side p := by
  obtain ⟨H, hH, hHbase, hloops⟩ := exists_handleSwap g
  refine ⟨H, hH, hHbase, hloops, fun Dt Db hDtf hDtt hDbf hDbt => ?_⟩
  let D : Bool → C(standardSurface g, (claspBottomTop g).exterior) := fun top => cond top Dt Db
  obtain ⟨hti, htr⟩ := (claspBottomTop g).isFaceArcs_top.injective_and_range hDtf hDtt
  obtain ⟨hbi, hbr⟩ := (claspBottomTop g).isFaceArcs_bottom.injective_and_range hDbf hDbt
  have hflat : ∀ top, ∀ x ∈ flatPart g,
      (D top x : (claspBottomTop g).carrier) = (claspBottomTop g).param (faceUnder top x) :=
    fun top => by cases top; exacts [hDbf, hDtf]
  have htube : ∀ top (i : Fin g) (t θ : ℝ), t ∈ Icc (0 : ℝ) 1 →
      spacePoint (D top (tubeStrip i (t, θ)) : (claspBottomTop g).carrier) =
        claspTube (faceArc top i) (if top then 1 - t else t, (Circle.exp θ : ℂ)) := by
    intro top i t θ ht
    rw [← handleTube_exp i ⟨t, ht⟩ θ]
    cases top
    exacts [congrArg spacePoint (hDbt i ⟨t, ht⟩ _), congrArg spacePoint (hDtt i ⟨t, ht⟩ _)]
  obtain ⟨h, Φ, hh, hΦ, hΦr, hΦ1, hΦ0, hΦs⟩ := exists_claspExteriorProduct g D
    (fun top => by cases top; exacts [hbi, hti]) hflat
    (fun top => by cases top; exacts [hbr, htr])
  let e : standardSurface g × Icc (-1 : ℝ) 1 ≃ₜ (claspBottomTop g).exterior :=
    hΦ.toHomeomorph.trans (Homeomorph.setCongr hΦr)
  have he1 : ∀ x, e (x, ⟨1, by norm_num⟩) = Dt x := fun x => Subtype.ext (hΦ1 x)
  have he0 : ∀ x, e (x, ⟨-1, by norm_num⟩) = Db (h x) := fun x => Subtype.ext (hΦ0 x)
  let pr : C((claspBottomTop g).exterior, standardSurface g) :=
    ⟨fun y => (e.symm y).1, continuous_fst.comp e.symm.continuous⟩
  have hprt : ∀ x, pr (Dt x) = x := fun x => by
    show (e.symm (Dt x)).1 = x
    rw [← he1, e.symm_apply_apply]
  have hprb : ∀ x, pr (Db x) = h.symm x := fun x => by
    show (e.symm (Db x)).1 = h.symm x
    conv_lhs => rw [← h.apply_symm_apply x, ← he0, e.symm_apply_apply]
  -- the path over the base point
  set b := surfaceBasepoint g
  have hbrim : max |(b : Space) 0| |(b : Space) 1| = 1 := by simp [b, surfaceBasepoint]
  have hk : h.symm b = b := (h.symm_apply_eq).2 (hh b hbrim).symm
  have hz : ∀ t : I, 1 - 2 * (t : ℝ) ∈ Icc (-1 : ℝ) 1 := fun t =>
    ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  let V : Path (D true b) (D false b) :=
    { toFun := fun t => e (b, ⟨1 - 2 * t, hz t⟩)
      continuous_toFun := e.continuous.comp (continuous_const.prodMk
        ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).subtype_mk _))
      source' := (congrArg (fun z => e (b, z)) (Subtype.ext (by simp))).trans (he1 b)
      target' := ((congrArg (fun z => e (b, z)) (Subtype.ext (by norm_num))).trans
        (he0 b)).trans (congrArg Db (hh b hbrim)) }
  have hV : InFront V := fun t => by
    have hp : !₂[(0 : ℝ), -1, 1 - 2 * (t : ℝ)] ∈ sideFaces := by
      refine ⟨by simp, ?_⟩
      simpa using abs_le.2 (hz t)
    show IsFront (spacePoint (Φ (b, ⟨1 - 2 * t, hz t⟩)))
    rw [hΦs b ⟨_, hp⟩ ⟨1 - 2 * t, hz t⟩ (by simp [b, surfaceBasepoint])
      (by simp [b, surfaceBasepoint]) (by simp)]
    show (!₂[(0 : ℝ), -1, 1 - 2 * (t : ℝ)] : Space) 1 ≤ _
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    exact le_trans (by norm_num) (neg_half_le_frontLimit _)
  have hprV : ∀ t, pr (V t) = b := fun t => congrArg Prod.fst (e.symm_apply_apply _)
  -- the difference of the two homeomorphisms fixes the based loops
  let k : standardSurface g ≃ₜ standardSurface g := H.trans h.symm
  have hkrim : ∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → k x = x :=
    fun x hx => by
      show h.symm (H x) = x
      rw [hH x (apply_two_eq_zero_of_rim x.2 hx) hx, h.symm_apply_eq, hh x hx]
  have hfix : ∀ (γ R : Path b b), (pushedPath H γ hHbase hHbase).Homotopic R →
      γ.Homotopic (pushedPath h.symm R hk hk) →
        mapOfEq (k : C(standardSurface g, standardSurface g)) (hkrim b hbrim)
          (fromPath (Path.Homotopic.Quotient.mk γ)) = fromPath (Path.Homotopic.Quotient.mk γ) := by
    intro γ R h1 h2
    rw [mapOfEq_fromPath_mk]
    exact congrArg fromPath
      ((mk_pushedPath h.symm h1 hk hk).trans (Path.Homotopic.Quotient.eq.2 h2).symm)
  obtain ⟨W, hW0, hW1, hWbij, hWrim⟩ := exists_isotopy_rim k hkrim fun a ha => by
    rcases ha with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hfix _ _ ((hloops i).1 _ fun s => rfl)
        (homotopic_of_conj pr hprt hprb hk hprV (mk_alphaLoop hflat htube V hV i))
    · exact hfix _ _ ((hloops i).2 _ fun s => rfl)
        (homotopic_of_conj pr hprt hprb hk hprV (mk_betaLoop hflat htube V hV i))
  -- the product after the isotopy
  let s : C(Icc (-1 : ℝ) 1, I) := ⟨fun z => ⟨(1 - (z : ℝ)) / 2,
      by linarith [z.2.2], by linarith [z.2.1]⟩,
    Continuous.subtype_mk ((continuous_const.sub continuous_subtype_val).div_const 2) _⟩
  have hs : s ⟨1, by norm_num⟩ = 0 ∧ s ⟨-1, by norm_num⟩ = 1 :=
    ⟨Subtype.ext (by simp [s]), Subtype.ext (by norm_num [s])⟩
  let Ψ : C(standardSurface g × Icc (-1 : ℝ) 1, (claspBottomTop g).carrier) :=
    ⟨fun q => Φ (W (s q.2, q.1), q.2), Φ.continuous.comp ((W.continuous.comp
      ((s.continuous.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd)⟩
  have : CompactSpace (standardSurface g) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface g)
  have : T2Space (claspBottomTop g).carrier :=
    (claspBottomTop g).isTopologicalManifold.t2Space
  refine ⟨Ψ, (Continuous.isClosedEmbedding Ψ.continuous fun p q hpq => ?_).isEmbedding, ?_,
    fun x => ?_, fun x => ?_, fun p => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hΦ.injective hpq)
    simp only at h1 h2
    rw [← h2] at h1
    exact Prod.ext ((hWbij _).1 h1) h2
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rw [← hΦr]; rintro _ ⟨q, rfl⟩; exact mem_range_self (W (s q.2, q.1), q.2)
    · obtain ⟨⟨x, z⟩, rfl⟩ := hΦr.symm.subset hy
      obtain ⟨x', hx'⟩ := (hWbij (s z)).2 x
      exact ⟨(x', z), congrArg (fun x => Φ (x, z)) hx'⟩
  · rw [show (Cobordism.identity g).top x = (x, (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1)) from
      productParam_top x]
    show Φ (W (s ⟨1, _⟩, x), _) = _
    rw [hs.1, hW0]
    exact hΦ1 x
  · rw [show (Cobordism.identity g).bottom x = (x, (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1)) from
      productParam_bottom x]
    show Φ (W (s ⟨-1, _⟩, x), _) = _
    rw [hs.2, hW1]
    refine (hΦ0 _).trans ?_
    show (Db (h (h.symm (H x))) : (claspBottomTop g).carrier) = _
    rw [h.apply_symm_apply]
  · set q := (Cobordism.identity g).side p
    have hz : (q.2 : ℝ) = (p : Space) 2 := productHeight_side p.2
    have hx : (q.1 : Space) = (p : Space) - (p : Space) 2 • vertical := by
      show (p : Space) - productHeight p • vertical = _
      rw [productHeight_side p.2]
    have h0 : (q.1 : Space) 0 = (p : Space) 0 := by rw [hx]; simp [vertical]
    have h1 : (q.1 : Space) 1 = (p : Space) 1 := by rw [hx]; simp [vertical]
    show Φ (W (s q.2, q.1), q.2) = _
    rw [hWrim _ _ (by rw [h0, h1]; exact p.2.1)]
    exact hΦs q.1 p q.2 h0 h1 hz

/-- **Stacks present composites.** -/
theorem stackPresents : StackPresents :=
  stackPresents_of_claspProduct exists_claspProduct

end FiniteTypeFoundations

end
