/-
Curves of a Heegaard surface as flat links of the collar of the standard handlebody.
-/
import Canon.Bridge.Proofs.BHMV.ConformalBlocks.SplittingOddOrder
import Canon.Bridge.Proofs.Export.TQFT.FlatShadow
import Canon.Bridge.Proofs.Export.TQFT.HoleSigns
import Canon.Bridge.Proofs.Export.TQFT.ClassModTwo
import Canon.Bridge.Proofs.Export.TQFT.SplittingMeridianDisc
import Canon.Bridge.Proofs.Export.TQFT.SplittingOperators
import Canon.Bridge.Proofs.Export.TQFT.PantsDiagram
import Canon.Export.TQFT.CollarSign
import Canon.Lemmas.FundamentalGroup.WindingSign
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TransversalDiagram

/-!
# Systems of curves of a Heegaard surface through the collar of the standard handlebody

A system of curves of a Heegaard surface is the shadow of a flat link of the thickened surface,
and conversely.  The operator of its class takes the empty link to the image of the vector of the
flat link in the collar of the standard handlebody; its signs are equal to those of another
system exactly when the two flat links have the same signs round the holes.

## Main results

* `Export.exists_collar_operator_ofLink`, `Export.exists_collar_curveClass_ofLink`
* `Export.exists_flat_of_link`, `Export.exists_link_of_flat`
* `Export.collarSign_eq_iff`
* `Export.isShadowTransverse_componentCurve_iff`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Export

open Canon Skein.OtherBridge

/-- The sign of the winding of a loop in the circle is the parity of the degree. -/
theorem loopSign_eq_degree (f : C(Circle, Circle)) :
    Canon.loopSign (fun t => f (Circle.exp (2 * Real.pi * t))) = (-1) ^ Circle.degree f := by
  obtain ⟨G, hG⟩ := Circle.exists_lift f
  obtain ⟨d, hd⟩ := Circle.exists_int_of_lift G.continuous hG
  rw [Circle.degree_eq_of_lift G.continuous hG (hd 0)]
  refine Canon.loopSign_eq_negOnePow (Canon.hasLogShift_of_angle (θ := fun t => G (2 * Real.pi * t))
    (G.continuous.comp (by fun_prop)) (fun t => hG _) fun t => ?_)
  rw [mul_add, mul_one, hd]

section Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [PathConnectedSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Links with the same class modulo two wind alike, modulo two, under every continuous map to
the circle. -/
theorem windingSign_eq_of_modTwoDegree (f : C(M, Circle)) (x : M) {L L' : Canon.FramedLink I M}
    (h : Canon.Skein.modTwoDegree x L = Canon.Skein.modTwoDegree x L') :
    L.windingSign f = L'.windingSign f := by
  obtain ⟨β, hβ⟩ := exists_comp_squareClass (FundamentalGroup.windingSign f x)
  have key : ∀ K : Canon.FramedLink I M,
      K.windingSign f = β (Canon.Skein.modTwoDegree x K) := fun K => by
    have hper : ∀ i, Periodic (fun t => K.curve i (t / (2 * Real.pi))) (2 * Real.pi) := fun i t => by
      show K.curve i ((t + 2 * Real.pi) / (2 * Real.pi)) = _
      rw [add_div, div_self Real.two_pi_pos.ne']
      exact congrArg Bundle.TotalSpace.proj (K.isFramedLinkBand.periodic i _)
    let c : Fin K.numComponents → C(Circle, M) := fun i =>
      Knot.curveLoop (fun t => K.curve i (t / (2 * Real.pi)))
        ((K.isFramedLinkBand.contMDiff_proj i).continuous.comp (continuous_id.div_const _)) (hper i)
    have hc : ∀ i (s : ℝ), c i (Circle.exp (2 * Real.pi * s)) = K.curve i s := fun i s =>
      (Knot.curveLoop_exp _ _ _ _).trans
        (congrArg (K.curve i) (mul_div_cancel_left₀ _ Real.two_pi_pos.ne'))
    choose g hg using fun i => FundamentalGroup.exists_representsLoop x (c i)
    rw [Canon.Skein.modTwoDegree_eq_prod K g fun i =>
      loopRepresents_of_representsLoop (hc i) (hg i), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hβ, FundamentalGroup.windingSign_of_representsLoop f (hg i), ← loopSign_eq_degree]
    exact congrArg Canon.loopSign (funext fun t => congrArg f (hc i t).symm)
  rw [key, key, h]

end Signs

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- A system of curves is the shadow of a flat link. -/
theorem exists_flat_of_link {n : ℕ} (C : Knot.Link (𝓡 2) F n) :
    ∃ L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval),
      L.IsFlat ∧ L.shadow = C.carrier ∧
      ∃ e : Fin L.numComponents ≃ Fin n, ∀ i t, (L.curve i t).1 = C (e i) (2 * Real.pi * t) := by
  have hd : Pairwise fun i j => Disjoint (componentCurve C i).range (componentCurve C j).range :=
    fun i j hij => disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ =>
      hij (C.injective (ha.trans hb.symm)).1
  obtain ⟨k, β, hβ, hset⟩ := Skein.exists_isBandFamily_iUnion_prod_Icc (I := 𝓡 2)
    (γ := fun i => (componentCurve C i).toFun) (a := fun _ => -1) (b := fun _ => 1)
    (fun _ => by norm_num) (fun i => (componentCurve C i).contMDiff_toFun)
    (fun i => (componentCurve C i).periodic)
    (fun i t h0 => (componentCurve C i).immersion t (by rw [h0]; rfl))
    (fun i => (componentCurve C i).injective_mod)
    (fun i j hij ⟨t, t', h⟩ => absurd h fun h =>
      Set.disjoint_left.1 (hd hij) ⟨t, rfl⟩ ⟨t', h.symm⟩)
    fun i t => BoundarylessManifold.isInteriorPoint
  obtain ⟨L, hL, hsh, -, e, he⟩ := exists_isFlat_thickeningClass (componentCurve C) hd
    ⟨_, k, β, hβ, rfl⟩ (hset.symm.trans iUnion_prod_const.symm)
  exact ⟨L, hL, hsh.trans (iUnion_congr fun i => range_componentCurve C i), e, he⟩

/-- The shadow of a flat link is a system of curves. -/
theorem exists_link_of_flat {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (hL : L.IsFlat) :
    ∃ C : Knot.Link (𝓡 2) F L.numComponents, C.carrier = L.shadow ∧
      ∀ i t, (L.curve i t).1 = C i (2 * Real.pi * t) := by
  obtain ⟨γ, hγ, hd, hsh⟩ := exists_simpleClosedCurves_shadow hL
  refine ⟨{
    toFun := fun i t => (γ i).toFun (t / (2 * Real.pi))
    contMDiff' := fun i =>
      (γ i).contMDiff_toFun.comp (contDiff_id.div_const _).contMDiff
    periodic' := fun i t => by
      show (γ i).toFun ((t + 2 * Real.pi) / (2 * Real.pi)) = _
      rw [add_div, div_self Real.two_pi_pos.ne']
      exact (γ i).periodic _
    mfderiv_ne_zero' := fun i t h0 => ?_
    injective' := fun i j a b h => ?_ }, ?_, fun i t => ?_⟩
  · refine (γ i).immersion (t / (2 * Real.pi)) ?_
    have e := curveVelocity_comp (I := 𝓡 2) (γ := (γ i).toFun)
      (h := fun s : ℝ => s / (2 * Real.pi)) (t := t)
      ((γ i).contMDiff_toFun.mdifferentiableAt (by simp)) (differentiableAt_id.div_const _)
    have h1 : curveVelocity (𝓡 2) ((γ i).toFun ∘ fun s => s / (2 * Real.pi)) t = 0 := by
      show mfderiv 𝓘(ℝ, ℝ) (𝓡 2) _ t (1 : ℝ) = 0
      exact congrArg (fun D => D (1 : ℝ)) h0
    rw [h1, show deriv (fun s : ℝ => s / (2 * Real.pi)) t = 1 / (2 * Real.pi) by simp] at e
    exact (smul_eq_zero.1 e.symm).resolve_left (by positivity)
  · obtain rfl : i = j := by
      by_contra hij
      exact Set.disjoint_left.1 (hd hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
    obtain ⟨m, hm⟩ := (γ i).injective_mod _ _ h
    refine ⟨rfl, -m, ?_⟩
    field_simp at hm
    push_cast
    linarith
  · rw [hsh]
    refine iUnion_congr fun i => Set.ext fun x => ⟨fun ⟨t, ht⟩ => ⟨_, ht⟩, fun ⟨t, ht⟩ =>
      ⟨2 * Real.pi * t, ?_⟩⟩
    show (γ i).toFun (2 * Real.pi * t / (2 * Real.pi)) = x
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    exact ht
  · show _ = (γ i).toFun (2 * Real.pi * t / (2 * Real.pi))
    rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', hγ]

omit [T2Space F] in
/-- Transversality of the shadow of a flat link to a system of curves. -/
theorem isShadowTransverse_componentCurve_iff {n k : ℕ} (C : Knot.Link (𝓡 2) F n)
    (P : Knot.Link (𝓡 2) F k) {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (e : Fin L.numComponents ≃ Fin n) (he : ∀ i t, (L.curve i t).1 = C (e i) (2 * Real.pi * t)) :
    (∀ j, L.IsShadowTransverse (componentCurve P j)) ↔
      ∀ i j a b, C i a = P j b → LinearIndependent ℝ
        ![(mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C i) a (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
          mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (P j) b (1 : ℝ)] := by
  have hpi := Real.two_pi_pos.ne'
  have hscale : ∀ u v : EuclideanSpace ℝ (Fin 2),
      LinearIndependent ℝ ![(2 * Real.pi) • u, (2 * Real.pi) • v] ↔ LinearIndependent ℝ ![u, v] :=
    fun u v => by
      rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
      refine forall₂_congr fun a b => imp_congr_left ?_
      rw [smul_comm a, smul_comm b, ← smul_add, smul_eq_zero_iff_right hpi]
  have hv : ∀ i s, (L.shadowVelocity (𝓡 2) Prod.fst i s : EuclideanSpace ℝ (Fin 2)) =
      (componentCurve C (e i)).velocity s := fun i s => by
    show (curveVelocity (𝓡 2) (fun u => (L.curve i u).1) s : EuclideanSpace ℝ (Fin 2)) = _
    rw [show (fun u => (L.curve i u).1) = fun u => C (e i) (2 * Real.pi * u) from funext (he i)]
    rfl
  constructor
  · intro h i j a b hab
    obtain ⟨i, rfl⟩ := e.surjective i
    have := h j i (a / (2 * Real.pi)) (b / (2 * Real.pi)) (by
      show _ = P j (2 * Real.pi * (b / (2 * Real.pi)))
      rw [he, mul_div_cancel₀ _ hpi, mul_div_cancel₀ _ hpi, hab])
    rw [hv, velocity_componentCurve, velocity_componentCurve, mul_div_cancel₀ _ hpi,
      mul_div_cancel₀ _ hpi] at this
    exact (hscale _ _).1 this
  · intro h j i s t hst
    rw [hv, velocity_componentCurve, velocity_componentCurve]
    exact (hscale _ _).2 (h _ _ _ _ ((he i s).symm.trans hst))

variable {g : ℕ} {oF : Manifold.Orientation (𝓡 2) F} (s : WRT.HeegaardSplitting oF g)

omit [T2Space F] in
/-- The sign of a system of curves at a map to the circle is the winding sign, in the collar of
the standard handlebody, of a flat link over the curves. -/
theorem collarSign_eq_windingSign (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]} (hcc : Continuous c)
    (hec : ∀ p (t : openUnitInterval), 1 / 2 < (t : ℝ) →
      (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ))))
    {n : ℕ} (C : Knot.Link (𝓡 2) F n)
    {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (η : Fin L.numComponents ≃ Fin n) (hη : ∀ i t, (L.curve i t).1 = C (η i) (2 * Real.pi * t))
    (f : C(s.lower, Circle)) :
    collarSign s C f = L.windingSign fun p => f (e (c p)) := by
  let m : openUnitInterval := ⟨3 / 4, by show (0 : ℝ) < _; norm_num, by show _ < (1 : ℝ); norm_num⟩
  have hz : ∀ d : Fin n → ℤ, (-1 : ℤˣ) ^ (∑ i, d i) = ∏ i, (-1 : ℤˣ) ^ d i := fun d =>
    by induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simp
      | cons i t hi h => rw [Finset.sum_cons, Finset.prod_cons, zpow_add, h]
  rw [collarSign, hz, Canon.FramedLink.windingSign]
  refine (Fintype.prod_equiv η _ _ fun i => ?_).symm
  refine Eq.trans ?_ (loopSign_eq_degree (f.comp (pushedLoop s C (η i))))
  have hmem : ∀ p : ℝ × ℝ, (1 - p.1) * ((L.curve i p.2).2 : ℝ) + p.1 * (3 / 4) ∈
      Ioo (0 : ℝ) 1 ∨ p.1 ∉ Icc (0 : ℝ) 1 := fun p => by
    by_cases hp : p.1 ∈ Icc (0 : ℝ) 1
    · refine Or.inl ((convex_Ioo (0 : ℝ) 1) (L.curve i p.2).2.2 m.2
        (by linarith [hp.2] : (0 : ℝ) ≤ 1 - p.1) hp.1 (by ring))
    · exact Or.inr hp
  let u : ℝ × ℝ → openUnitInterval := fun p =>
    ⟨(1 - (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ)) * ((L.curve i p.2).2 : ℝ) +
      (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) * (3 / 4),
      (hmem (_, p.2)).resolve_right fun h => h (projIcc (0 : ℝ) 1 zero_le_one p.1).2⟩
  have hcur : Continuous fun t => L.curve i t :=
    (L.isFramedLinkBand.contMDiff_proj i).continuous
  have hu : Continuous u := by
    refine Continuous.subtype_mk ?_ _
    have h2 : Continuous fun p : ℝ × ℝ => ((L.curve i p.2).2 : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp (hcur.comp continuous_snd))
    have h1 : Continuous fun p : ℝ × ℝ => (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) :=
      continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
    fun_prop
  let G : ℝ × ℝ → Circle := fun p => f (e (c ((L.curve i p.2).1, u p)))
  have hG : Continuous G := f.continuous.comp (e.continuous.comp (hcc.comp
    ((continuous_fst.comp (hcur.comp continuous_snd)).prodMk hu)))
  have hGp : ∀ a, Periodic (fun t => G (a, t)) 1 := fun a t => by
    have hp : L.curve i (t + 1) = L.curve i t :=
      congrArg Bundle.TotalSpace.proj (L.isFramedLinkBand.periodic i t)
    simp only [G, u, hp]
  refine Eq.trans ?_ ((Canon.loopSign_eq_of_homotopy hG hGp 0 1).trans ?_)
  · refine congrArg Canon.loopSign (funext fun t => ?_)
    show f (e (c (L.curve i t))) = G (0, t)
    refine congrArg (fun q => f (e (c q))) (Prod.ext rfl (Subtype.ext ?_))
    simp [u]
  · refine congrArg Canon.loopSign (funext fun t => ?_)
    show G (1, t) = f (pushedLoop s C (η i) (Circle.exp (2 * Real.pi * t)))
    refine congrArg f (Subtype.ext ?_)
    rw [show u (1, t) = m from Subtype.ext (by simp [u, m]), hec _ m (by norm_num [m]), hη]
    refine Eq.trans ?_ (congrArg Subtype.val (Knot.curveLoop_exp _ _ _ _)).symm
    show s.bicollar (_, -2 * (1 - (3 / 4 : ℝ))) = s.bicollar (_, -1 / 2)
    norm_num

omit [T2Space F] in
/-- Links of the collar with the same signs round the holes wind alike, modulo two, under every
map of the first handlebody to the circle. -/
theorem windingSign_eq_of_collarSigns_eq
    (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    {L L' : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (h : collarSigns c L = collarSigns c L') (f : C(s.lower, Circle)) :
    L.windingSign (fun p => f (e (c p))) = L'.windingSign fun p => f (e (c p)) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (standardHandlebodyUnion [g]))
  exact windingSign_eq_of_modTwoDegree (f.comp ⟨e, e.continuous⟩) x
    (L := L.map hc.contMDiff hc.injective hc.injective_mfderiv)
    (L' := L'.map hc.contMDiff hc.injective hc.injective_mfderiv)
    ((modTwoDegree_eq_iff_holeAngle x).2 fun q => congrFun h q)

omit [T2Space F] in
/-- Two systems of curves have the same signs exactly when flat links over them have the same
signs round the holes of the standard handlebody. -/
theorem collarSign_eq_iff
    (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
    {c : F × openUnitInterval → standardHandlebodyUnion [g]}
    (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
      (standardHandlebodyOrientation [g]) c)
    (hec : ∀ p (t : openUnitInterval), 1 / 2 < (t : ℝ) →
      (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ))))
    {n n' : ℕ} (C : Knot.Link (𝓡 2) F n) (C' : Knot.Link (𝓡 2) F n')
    {L L' : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)}
    (η : Fin L.numComponents ≃ Fin n) (hη : ∀ i t, (L.curve i t).1 = C (η i) (2 * Real.pi * t))
    (η' : Fin L'.numComponents ≃ Fin n')
    (hη' : ∀ i t, (L'.curve i t).1 = C' (η' i) (2 * Real.pi * t)) :
    collarSign s C = collarSign s C' ↔ collarSigns c L = collarSigns c L' := by
  have hcc := hc.contMDiff.continuous
  refine ⟨fun h => funext fun q => ?_, fun h => funext fun f => ?_⟩
  · let f : C(s.lower, Circle) := ⟨fun y => BHMVPlanar.holeAngle q (e.symm y),
      (BHMVPlanar.continuous_holeAngle q).comp e.symm.continuous⟩
    have := congrFun h f
    rw [collarSign_eq_windingSign s e hcc hec C η hη f,
      collarSign_eq_windingSign s e hcc hec C' η' hη' f] at this
    simpa [f, collarSigns] using this
  · rw [collarSign_eq_windingSign s e hcc hec C η hη f,
      collarSign_eq_windingSign s e hcc hec C' η' hη' f]
    exact windingSign_eq_of_collarSigns_eq s e hc h f

variable [CompactSpace F]

omit [CompactSpace F] in
/-- The class of the shadow of a flat link is that of a link in the class of the flat link. -/
theorem exists_mk_eq_curveClass_shadow (oF : Manifold.Orientation (𝓡 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval)} (hL : L.IsFlat) :
    ∃ W : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      thickeningClass L =
          Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) W ∧
      Skein.curveClass oF R A L.shadow =
        Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A W := by
  obtain ⟨W, hW, hWc⟩ := exists_prod_Icc_thickeningClass hL
  refine ⟨W, hWc, ?_⟩
  rw [Skein.curveClass_of_boundaryless]
  refine congrArg _ (Skein.FramedLink.ext ?_)
  rw [← hW]
  exact Skein.FramedLink.coe_ofSet W.exists_bands

/-- A boundary collar of the standard handlebody and a map of its state space onto the space of
the splitting under which every link of the thickened surface goes to the vector of its operator
at the empty link. -/
theorem exists_collar_operator_ofLink (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
      (c : F × openUnitInterval → standardHandlebodyUnion [g])
      (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
        (standardHandlebodyOrientation [g]) c)
      (Θ : bhmvStateSpace R A [g] →ₗ[R] WRT.BHMVSpace s R A),
      (∀ p (t : openUnitInterval), 1 / 2 < (t : ℝ) →
        (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ)))) ∧
      ∀ (L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval))
        (U : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        thickeningClass L =
            Quotient.mk (Skein.FramedLink.isotopySetoid ((𝓡 2).prod 𝓘(ℝ)) (F × ℝ)) U →
        WRT.skeinOperator s R A (Skein.SkeinModule.mk (Skein.thickenedOrientation oF) R A U)
            (WRT.BHMVSpace.ofLink s R A ∅) =
          Θ (collarVector hc R A (Canon.SkeinModule.mk _ R A L)) := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨ΦL, -, hΦL⟩ := exists_hom_of_triple s.lowerOrientation R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨π, -, hπ⟩ := exists_algHom_surjective_of_triple oF R A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨e, he, Θ, -, hΘ⟩ := exists_stateSpace_surjection s ΦL hΦL
  obtain ⟨c, hc, hec⟩ := s.exists_isBoundaryCollar he
  refine ⟨e, c, hc, Θ, bicollar_height_of_raise s e hec, fun L U hU => ?_⟩
  let L₁ := L.map Canon.Skein.contMDiff_raise Canon.Skein.raise_injective
    Canon.Skein.injective_mfderiv_raise
  let O : Canon.FramedLink (𝓡 3) (standardHandlebodyUnion [g]) := Canon.FramedLink.emptyLink _ _
  have hO : O.image = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨i, -, -⟩ := Canon.FramedLink.mem_image.1 hx
    exact i.elim0
  have hempty : WRT.BHMVSpace.ofLink s R A ∅ = WRT.BHMVSpace.mk s R A
      (ΦL (Canon.SkeinModule.map R A e.contMDiff e.injective he
        (Canon.SkeinModule.mk _ R A O))) := by
    rw [Canon.SkeinModule.map_mk, hΦL _ ∅ (linkClass_eq_empty _ rfl)]
    rfl
  rw [← hπ L U hU, hempty, skeinOperator_map_upperHalf s ΦL hΦL π hπ he hc hec L O
    (hO ▸ empty_disjoint _) (hO ▸ disjoint_empty _), ← hΘ]
  refine congrArg Θ ?_
  rw [collarVector_mk]
  refine congrArg (Submodule.mkQ _) (Canon.SkeinModule.mk_eq_mk_of_isIsotopic ?_)
  refine Relation.EqvGen.trans _ (L₁.map hc.contMDiff hc.injective hc.injective_mfderiv) _
    (Canon.FramedLink.isIsotopic_of_support_eq ?_) (Canon.FramedLink.IsIsotopic.map ?_ _ _ _)
  · rw [Canon.FramedLink.support_union]
    simp [O, Canon.FramedLink.support, Canon.FramedLink.emptyLink]
    rfl
  · show (L.map _ _ _).IsIsotopic L
    rw [L.map_congr Canon.Skein.raise_eq_vmap]
    exact Canon.FramedLink.isIsotopic_map_vmap Canon.Skein.upperHalf L

/-- Under the same collar and map the flat links go to the vectors of the classes of their
shadows. -/
theorem exists_collar_curveClass_ofLink (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
      (c : F × openUnitInterval → standardHandlebodyUnion [g])
      (hc : IsBoundaryCollar (Canon.Skein.thickeningOrientation oF.toOther)
        (standardHandlebodyOrientation [g]) c)
      (Θ : bhmvStateSpace R A [g] →ₗ[R] WRT.BHMVSpace s R A),
      (∀ p (t : openUnitInterval), 1 / 2 < (t : ℝ) →
        (e (c (p, t)) : SphereThree) = s.bicollar (p, -2 * (1 - (t : ℝ)))) ∧
      ∀ L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × openUnitInterval), L.IsFlat →
        WRT.skeinOperator s R A (Skein.curveClass oF R A L.shadow)
            (WRT.BHMVSpace.ofLink s R A ∅) =
          Θ (collarVector hc R A (Canon.SkeinModule.mk _ R A L)) := by
  obtain ⟨e, c, hc, Θ, hec, hΘ⟩ := exists_collar_operator_ofLink s R A
  refine ⟨e, c, hc, Θ, hec, fun L hL => ?_⟩
  obtain ⟨W, hWc, hW⟩ := exists_mk_eq_curveClass_shadow oF R A hL
  rw [hW, hΘ L W hWc]

end Export

end
