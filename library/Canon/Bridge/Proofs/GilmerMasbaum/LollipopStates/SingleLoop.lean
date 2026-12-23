/-
The standard model of a lollipop tree that is a single loop.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.GraphVector
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopLattice
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.CurveClass
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.EssentialLoop
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.PictureVector
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.RegionMap
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.VertexBox
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Fills
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.Plane
import Canon.Lemmas.ContinuousLog.Annulus

/-!
# A single loop

For `g = 1` a lollipop tree is a loop onto which the annulus retracts.  Drawn in the plane less
a point, the circle of a state of the loop coloured `1` has no logarithm of the distance from the
point, by the retraction, and neither has a petal, so the two are homotopic off the point: the
state has the vector of the loop round the hole.  With colour `0` the state is empty.

## Main results

* `WRT.hasStandardModel_of_isLollipopTree_one`.
-/

noncomputable section

open Set Function Complex
open scoped Manifold ContDiff Real

namespace Canon.BHMVPlanar

open Canon.PlanarMatching (petalSize)

/-- A picture of one strand round the one hole has no logarithm of the distance from its
middle. -/
theorem IsPetalPicture.not_hasLogOn {x : Fin (petalSize fun _ : Fin 1 => 1) → ℝ}
    {M : PlanarMatching 0 (petalSize fun _ : Fin 1 => 1)} {C : Set (ℝ × ℝ)}
    (h : IsPetalPicture (fun _ : Fin 1 => 1) x M 0 C) :
    ¬ _root_.ContinuousLog.HasLogOn (fun z => z - (petalCentre (0 : Fin 1) : ℂ))
      (equivRealProdCLM ⁻¹' C) := by
  rintro ⟨φ, hφ, hexp⟩
  set c : ℝ := petalCentre (0 : Fin 1)
  obtain ⟨H, hH, hHs, -⟩ := h.high 0
  obtain ⟨lo, hlow⟩ := h.low
  obtain ⟨K, O, hT, hK, -, -, -, -⟩ := hlow.exists_pieces
  obtain ⟨-, hHconn, hHl, hHr, -⟩ := hHs 0
  set l := leftLeg (a := fun _ : Fin 1 => 1) ⟨0, 0⟩
  set r := rightLeg (a := fun _ : Fin 1 => 1) ⟨0, 0⟩
  obtain ⟨hxl, hxr⟩ := h.side ⟨0, 0⟩
  obtain ⟨-, hKconn, hKl, hKp, -⟩ := hK (Sum.inr l)
  have hlr : l ≠ r := fun e => by
    have : x l = x r := congrArg x e
    simp only [l, r] at this
    linarith
  have hKr : cutPoint x r ∈ K (Sum.inr l) := by
    have hp : M.partner (Sum.inr l) = Sum.inr r := by
      rcases hz : M.partner (Sum.inr l) with i | i
      · exact i.elim0
      · have hne : i ≠ l := fun e => M.partner_ne _ (hz.trans (congrArg _ e))
        have hsize : petalSize (fun _ : Fin 1 => 1) = 2 := by simp [petalSize]
        have : i = r := Fin.ext (by
          have := i.isLt; have := l.isLt; have := r.isLt
          have := Fin.val_ne_of_ne hne; have := Fin.val_ne_of_ne hlr
          omega)
        rw [this]
    rw [← hKp, hp]
    exact (hK (Sum.inr r)).2.2.1
  have hKC : K (Sum.inr l) ⊆ C ∩ lowBox 1 := fun q hq =>
    hT.symm.subset (.inl (mem_iUnion.2 ⟨_, hq⟩))
  have hHC : H 0 ⊆ C ∩ petalCell c := fun q hq => hH.symm.subset (mem_iUnion.2 ⟨_, hq⟩)
  -- the two branches of the logarithm
  set upper : ℂ → ℂ := fun z => log (-I * (z - c)) + π / 2 * I
  set lower : ℂ → ℂ := fun z => log (I * (z - c)) - π / 2 * I
  have key : ∀ {S : Set (ℝ × ℝ)}, IsConnected S → S ⊆ C → ∀ (w : ℂ → ℂ) (σ : ℂ),
      (σ = 1 ∨ σ = -1) → (∀ z, w z = log (σ * I * (z - c)) - σ * (π / 2 * I)) →
      (∀ q ∈ S, σ * I * ((equivRealProdCLM.symm q : ℂ) - c) ∈ slitPlane) →
      ∀ q ∈ S, ∀ q' ∈ S, φ (equivRealProdCLM.symm q) - w (equivRealProdCLM.symm q) =
        φ (equivRealProdCLM.symm q') - w (equivRealProdCLM.symm q') := by
    intro S hS hSC w σ hσ hw hslit q hq q' hq'
    have hS' : IsPreconnected (equivRealProdCLM.symm '' S) :=
      hS.isPreconnected.image _ equivRealProdCLM.symm.continuous.continuousOn
    have hmem : equivRealProdCLM.symm '' S ⊆ equivRealProdCLM ⁻¹' C := by
      rintro _ ⟨p, hp, rfl⟩
      simpa using hSC hp
    have hwc : ContinuousOn w (equivRealProdCLM.symm '' S) := by
      refine (ContinuousOn.sub (ContinuousOn.clog (by fun_prop) ?_) continuousOn_const).congr
        fun z _ => hw z
      rintro _ ⟨p, hp, rfl⟩
      exact hslit p hp
    obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq hS' (hφ.mono hmem) hwc (fun z hz => by
      rw [← hexp z (hmem hz)]
      obtain ⟨p, hp, rfl⟩ := hz
      have hne := slitPlane_ne_zero (hslit p hp)
      rw [hw, exp_sub, exp_log hne]
      rcases hσ with rfl | rfl
      · rw [show (1 : ℂ) * (π / 2 * I) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
        simp
      · rw [show (-1 : ℂ) * (π / 2 * I) = ((-(π / 2) : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I]
        simp) (mem_image_of_mem _ hq)
    rw [hn _ (mem_image_of_mem _ hq), hn _ (mem_image_of_mem _ hq')]
    ring
  have hup := key hHconn (fun q hq => (hHC hq).1) upper (-1) (.inr rfl)
    (fun z => by simp only [upper]; ring_nf) (fun q hq => by
      obtain ⟨-, hy, hout⟩ := (hHC hq).2
      rw [mem_slitPlane_iff]
      simp
      by_cases hx : q.1 = c
      · left
        rw [hx, sub_self] at hout
        rcases le_or_gt q.2 0 with hq0 | hq0
        · rw [max_eq_right hq0] at hout
          norm_num at hout
        · exact hq0
      · right
        exact sub_ne_zero.2 (Ne.symm hx)) (cutPoint x l) hHl (cutPoint x r) hHr
  have hdown := key hKconn (fun q hq => (hKC hq).1) lower 1 (.inl rfl)
    (fun z => by simp only [lower, one_mul]) (fun q hq => by
      rw [mem_slitPlane_iff]
      left
      have := (hKC hq).2.2.2
      simp
      linarith) (cutPoint x l) hKl (cutPoint x r) hKr
  have hd : upper (equivRealProdCLM.symm (cutPoint x l)) -
      lower (equivRealProdCLM.symm (cutPoint x l)) =
      upper (equivRealProdCLM.symm (cutPoint x r)) -
        lower (equivRealProdCLM.symm (cutPoint x r)) := by linear_combination hdown - hup
  have him := congrArg Complex.im hd
  simp only [upper, lower, sub_im, add_im, log_im] at him
  have e : ∀ z : ℂ, I * z = -(-I * z) := fun z => by ring
  set u := -I * ((equivRealProdCLM.symm (cutPoint x l) : ℂ) - c)
  set v := -I * ((equivRealProdCLM.symm (cutPoint x r) : ℂ) - c)
  have hu : 0 < u.im := by simp [u, cutPoint]; exact hxl
  have hv : v.im < 0 := by simp [v, cutPoint]; exact hxr
  rw [e ((equivRealProdCLM.symm (cutPoint x l) : ℂ) - c),
    e ((equivRealProdCLM.symm (cutPoint x r) : ℂ) - c), arg_neg_eq_arg_sub_pi_of_im_pos hu,
    arg_neg_eq_arg_add_pi_of_im_neg hv] at him
  linarith [Real.pi_pos]

end Canon.BHMVPlanar

namespace WRT

open ContinuousLog (HasLogOn)
open Skein (StripGraph FramedLink)

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- The state of a loop coloured `1` is connected and has no logarithm of a function that has
none on the surface, which retracts onto the loop. -/
theorem not_hasLogOn_loopState {G : StripGraph F 1 1}
    (hret : Topology.IsDeformationRetract G.support) {colour : Fin 1 → ℕ} (h1 : colour 0 = 1)
    {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}
    (hC : G.IsState colour D C) {f : F → ℂ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0)
    (hlog : ¬ HasLogOn f univ) : IsPreconnected C ∧ C.Nonempty ∧ ¬ HasLogOn f C := by
  classical
  set Q := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  set k : Fin (colour 0) := ⟨0, by omega⟩
  have hk : ∀ i : Fin (colour 0), i = k := fun i => Fin.ext (by have := i.isLt; simp [k]; omega)
  set P : Bool → F := fun b => G.endPoint colour 0 b k
  set S := C ∩ G.strip 0 '' Q
  set T := C ∩ G.disc 0
  have hv : ∀ b, G.ends 0 b = 0 := fun b => Subsingleton.elim _ _
  have hPC : ∀ b, P b ∈ C ∧ P b ∈ G.disc 0 := fun b => by
    obtain ⟨h2, h3⟩ := Skein.StripGraph.endPoint_mem_of_isState hC 0 b k
    exact ⟨h2, hv b ▸ h3⟩
  have hPS : ∀ b, P b ∈ S := fun b =>
    ⟨(hPC b).1, ⟨_, ⟨by cases b <;> simp, Ioo_subset_Icc_self
      (Skein.cableCentre_mem_Ioo k)⟩, rfl⟩⟩
  -- every piece holds both ends
  have hS : ∀ x ∈ S, ∀ b, P b ∈ connectedComponentIn S x := fun x hx b => by
    obtain ⟨a, ha⟩ := hC.2.2.1 0 x hx
    have hmem : ∀ c, G.diagramPoint colour 0 c = P false ∨ G.diagramPoint colour 0 c = P true := by
      rintro (i | i)
      · exact .inl (by rw [hk i]; rfl)
      · exact .inr (by rw [hk i]; rfl)
    have hne : G.diagramPoint colour 0 a ≠ G.diagramPoint colour 0 ((D 0).1 a) := fun e =>
      (D 0).2.2.1 a (G.diagramPoint_injective colour 0 e).symm
    have hb : P b ∈ ({G.diagramPoint colour 0 a,
        G.diagramPoint colour 0 ((D 0).1 a)} : Set F) := by
      rcases hmem a with e | e <;> rcases hmem ((D 0).1 a) with e' | e'
      · exact absurd (e.trans e'.symm) hne
      · cases b <;> simp [e, e']
      · cases b <;> simp [e, e']
      · exact absurd (e.trans e'.symm) hne
    exact (ha.symm.subset hb).1
  have hT : ∀ x ∈ T, ∀ b, P b ∈ connectedComponentIn T x := fun x hx b => by
    obtain ⟨h, hh, h', hh', hne, i, i', e⟩ := hC.2.2.2 0 x hx
    obtain ⟨a, s⟩ := h
    obtain ⟨a', s'⟩ := h'
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : a' = 0 := Subsingleton.elim _ _
    have hs : s ≠ s' := fun e => hne (by rw [e])
    have hb : P b ∈ ({G.endPoint colour 0 s i, G.endPoint colour 0 s' i'} : Set F) := by
      rw [hk i, hk i']
      cases s <;> cases s' <;> cases b <;> simp_all [P]
    exact (e.symm.subset hb).1
  have hpre : ∀ {X : Set F} {p : F}, p ∈ X → (∀ x ∈ X, p ∈ connectedComponentIn X x) →
      IsPreconnected X := fun {X p} hp h => by
    have : X = connectedComponentIn X p := Subset.antisymm (fun x hx => by
      rw [← connectedComponentIn_eq (h x hx)]
      exact mem_connectedComponentIn hx) (connectedComponentIn_subset _ _)
    rw [this]
    exact isPreconnected_connectedComponentIn
  have hSc : IsPreconnected S := hpre (hPS false) fun x hx => hS x hx false
  have hTc : IsPreconnected T := hpre (show P false ∈ T from hPC false) fun x hx => hT x hx false
  have hCeq : C = S ∪ T := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset inter_subset_left inter_subset_left)
    rcases hC.1 hx with h | h
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact .inr ⟨hx, (Subsingleton.elim v 0) ▸ hv⟩
    · obtain ⟨v, hv⟩ := mem_iUnion.1 h
      exact .inl ⟨hx, (Subsingleton.elim v 0) ▸ hv⟩
  refine ⟨hCeq ▸ hSc.union (P false) (hPS false) (hPC false) hTc, ⟨_, (hPC false).1⟩, ?_⟩
  rintro ⟨φ, hφ, hexp⟩
  -- logarithms on the strip and on the disc
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hstrip := (G.contMDiffOn_strip 0).continuousOn
  obtain ⟨χ, hχ, hχe⟩ := ContinuousLog.hasLogOn_of_isCompact_convex hQ
    ((convex_Icc _ _).prod (convex_Icc _ _)) (hf.comp_continuousOn hstrip) fun q _ => h0 _
  obtain ⟨d⟩ := G.disc_homeomorph 0
  obtain ⟨ψ, hψ, hψe⟩ := Standardisation.Extraction.hasLogOn_of_homeomorph_closedBall d
    hf.continuousOn fun x _ => h0 x
  have hinj : InjOn (G.strip 0) Q := fun q hq q' hq' e => (G.strip_injective 0 0 q hq q' hq' e).2
  have hleft : ∀ q ∈ Q, invFunOn (G.strip 0) Q (G.strip 0 q) = q := fun q hq =>
    hinj.leftInvOn_invFunOn hq
  obtain ⟨n, hn⟩ := ContinuousLog.exists_int_of_exp_eq hSc (hφ.mono inter_subset_left)
    ((hχ.comp (Standardisation.continuousOn_invFunOn hQ hstrip hinj) (by
      rintro _ ⟨q, hq, rfl⟩
      rwa [hleft q hq])).mono inter_subset_right) (fun x hx => by
      obtain ⟨hxC, q, hq, rfl⟩ := hx
      rw [← hexp _ hxC, comp_apply, hleft q hq, ← hχe q hq]
      rfl) (hPS false)
  obtain ⟨j, hj⟩ := ContinuousLog.exists_int_of_exp_eq hTc (hφ.mono inter_subset_left)
    (hψ.mono inter_subset_right) (fun x hx => by rw [← hexp x hx.1, ← hψe x hx.2])
    (show P false ∈ T from hPC false)
  set τ : ℂ := (n - j : ℤ) * (2 * π * I)
  have hτ : ∀ q, exp (χ q + τ) = exp (χ q) := fun q => by
    rw [exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hagree : ∀ e' b, ∀ s ∈ Icc (-1 : ℝ) 1, χ (Standardisation.endRe b, s) + τ =
      ψ (G.strip e' (Standardisation.endRe b, s)) := by
    intro e' b s hs
    obtain rfl : e' = 0 := Subsingleton.elim _ _
    have hend : ∀ t ∈ Icc (-1 : ℝ) 1, (Standardisation.endRe b, t) ∈ Q ∧
        G.strip 0 (Standardisation.endRe b, t) ∈ G.disc 0 := fun t ht =>
      ⟨⟨Standardisation.endRe_mem b, ht⟩,
        (congrArg G.disc (hv b)).subset (G.strip_end_mem_disc 0 b ht)⟩
    obtain ⟨l, hl⟩ := ContinuousLog.exists_int_of_exp_eq
      (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1))
      (φ := fun t => χ (Standardisation.endRe b, t) + τ)
      (ψ := fun t => ψ (G.strip 0 (Standardisation.endRe b, t)))
      ((hχ.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
        (hend t ht).1).add continuousOn_const)
      (hψ.comp (hstrip.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
        (hend t ht).1) fun t ht => (hend t ht).2)
      (fun t ht => by
        rw [hτ, ← hχe _ (hend t ht).1, ← hψe _ (hend t ht).2]
        rfl)
      (Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo k))
    set t₀ := Skein.cableCentre (colour 0) k
    have ht₀ : t₀ ∈ Icc (-1 : ℝ) 1 :=
      Ioo_subset_Icc_self (Skein.cableCentre_mem_Ioo k)
    have hP : G.strip 0 (Standardisation.endRe b, t₀) = P b := by cases b <;> rfl
    have e1 := hn (P b) (hPS b)
    have e2 := hj (P b) ⟨(hPC b).1, (hPC b).2⟩
    have e3 := hl t₀ ht₀
    simp only [hP] at e3
    rw [comp_apply, ← hP, hleft _ (hend t₀ ht₀).1, hP] at e1
    have hl0 : (l : ℂ) * (2 * π * I) = 0 := by
      simp only [τ] at e3
      push_cast at e3
      linear_combination e2 - e1 - e3
    have := hl s hs
    linear_combination this + hl0
  have : Nonempty F := ⟨P false⟩
  obtain ⟨Φ, hΦ, hΦd, hΦs⟩ := Standardisation.Extraction.exists_continuousOn_support G
    (Y := ℂ) (fun _ => ψ) (fun _ q => χ q + τ)
    (fun v => by obtain rfl : v = 0 := Subsingleton.elim _ _; exact hψ)
    (fun _ => hχ.add continuousOn_const) fun e' b s hs => hagree e' b s hs
  refine hlog (Standardisation.Extraction.hasLogOn_univ_of_isDeformationRetract hret hf h0
    ⟨Φ, hΦ, fun x hx => ?_⟩)
  rcases hx with hx | hx
  · obtain ⟨v, hx⟩ := mem_iUnion.1 hx
    obtain rfl : v = 0 := Subsingleton.elim _ _
    rw [hΦd 0 hx, hψe x hx]
  · obtain ⟨e', q, hq, rfl⟩ := mem_iUnion.1 hx
    obtain rfl : e' = 0 := Subsingleton.elim _ _
    rw [hΦs 0 q hq, hτ, ← hχe q hq]
    rfl

open Canon.BHMVPlanar (planarRegion petalCentre transferVector loopVector treeVector)
open Canon.PlanarMatching (petalSize)

/-- A diagram on at most one strand is the only one. -/
theorem diagram_subsingleton {n : ℕ} (hn : n ≤ 1) :
    Subsingleton (TemperleyLiebB.Diagram n n) := by
  refine ⟨fun a b => Subtype.ext (funext fun x => ?_)⟩
  have ha := a.2.2.1 x
  have hb := b.2.2.1 x
  rcases hax : a.1 x with i | i <;> rcases hbx : b.1 x with k | k <;> rcases x with y | y <;>
    rw [hax] at ha <;> rw [hbx] at hb <;>
    simp only [ne_eq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, Fin.ext_iff]
      at * <;>
    omega

variable [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F}

/-- With at most one strand on each edge the skein of a coloured graph is its one state. -/
theorem exists_state_of_isColouredSkein {nV nE : ℕ} {G : StripGraph F nV nE} {A : ℂˣ}
    {colour : Fin nE → ℕ} (hcol : ∀ e, colour e ≤ 1)
    {x : Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A}
    (hx : G.IsColouredSkein o A colour x) :
    ∃ D C, ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), G.IsState colour D C ∧
      (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1 ∧
      x = Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L := by
  classical
  obtain ⟨L, hL, rfl⟩ := hx
  have := fun e => diagram_subsingleton (hcol e)
  let D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e) := fun e =>
    TemperleyLiebB.Diagram.id _
  obtain ⟨C, hC, hLC⟩ := hL D
  refine ⟨D, C, L D, hC, hLC, ?_⟩
  rw [Finset.sum_eq_single D (fun D' _ h => absurd (Subsingleton.elim D' D) h)
    fun h => absurd (Finset.mem_univ D) h, Finset.prod_eq_one fun e _ => ?_, one_smul]
  exact TemperleyLiebB.eps_jonesWenzl _ _

/-- A closed tangle on no strands that is the unit closes to the empty diagram. -/
theorem stableClose_one {δ : ℂ} (hδ : δ ≠ 0) {N : ℕ} (hN : N = 0)
    (M : Canon.PlanarMatching 0 N) :
    Canon.TL.stableClose hδ N 1 = Canon.TL.diagram δ M := by
  subst hN
  rw [show M = Canon.PlanarMatching.id 0 from Canon.PlanarMatching.ext (funext fun z =>
    z.elim Fin.elim0 Fin.elim0), Canon.TL.diagram_id, ← Canon.TL.stableOf_id 0,
    Canon.TL.stableClose_stableOf]

/-- The cup closes to the one diagram on two points. -/
theorem stableClose_cup {δ : ℂ} (hδ : δ ≠ 0) {N : ℕ} (hN : N = 1 + 1)
    (M : Canon.PlanarMatching 0 N) :
    Canon.TL.stableClose hδ N (Canon.TL.stableStrands δ).cup = Canon.TL.diagram δ M := by
  subst hN
  rw [show M = Canon.PlanarMatching.nestedCup 1 from ?_,
    show (Canon.TL.stableStrands δ).cup = (Canon.TL.stableStrands δ).arcCup 1 by
      simp [Canon.StrandShift.arcCup_succ],
    Canon.TL.arcCup_stableStrands, Canon.TL.stableClose_stableOf]
  refine Canon.PlanarMatching.ext (funext ?_)
  rintro (i | i)
  · exact i.elim0
  · rw [Canon.PlanarMatching.nestedCup_partner]
    have h := M.partner_ne (Sum.inr i)
    rcases hz : M.partner (Sum.inr i) with k | k
    · exact k.elim0
    · rw [hz] at h
      congr 1
      have h' : (k : ℕ) ≠ i := fun e => h (congrArg _ (Fin.ext e))
      exact Fin.ext (by have := k.isLt; have := i.isLt; simp; omega)

/-- A nonempty connected union of disjoint closed curves is one of them. -/
theorem exists_eq_range_of_isPreconnected {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {η : Fin n → ℝ → X} (hc : ∀ i, Continuous (η i)) (hp : ∀ i, Periodic (η i) 1)
    (hd : ∀ i k s t, η i s = η k t → i = k) (hcon : IsPreconnected (⋃ i, range (η i)))
    (hne : (⋃ i, range (η i)).Nonempty) : ∃ i, (⋃ k, range (η k)) = range (η i) := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 hq
  refine ⟨i, Subset.antisymm ?_ (subset_iUnion (fun k => range (η k)) i)⟩
  have hcl : ∀ k, IsClosed (range (η k)) := fun k =>
    ((hp k).compact_of_continuous one_ne_zero (hc k)).isClosed
  have hdis : Disjoint (range (η i)) (⋃ k : {k // k ≠ i}, range (η k)) :=
    disjoint_iUnion_right.2 fun k => disjoint_left.2 (by
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact k.2 (hd _ _ _ _ ht))
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hcon _ _ (hcl i)
    (isClosed_iUnion_of_finite fun k : {k // k ≠ i} => hcl k) (iUnion_subset fun k => ?_)
    (by rw [disjoint_iff_inter_eq_empty.1 hdis, inter_empty])).resolve_right fun h => ?_
  · by_cases h : k = i
    · exact h ▸ subset_union_left
    · exact (subset_iUnion (fun k : {k // k ≠ i} => range (η k)) ⟨k, h⟩).trans subset_union_right
  · exact disjoint_left.1 hdis hi (h hq)

/-- A connected vertical band is drawn as one smooth loop. -/
theorem exists_isLoop_of_framedLink {e : F → ℂ} (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hei : Injective e) {C : Set F} {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (hCc : IsPreconnected C) (hCne : C.Nonempty) :
    ∃ c : ℝ → ℂ, Canon.PlaneCurves.IsLoop c ∧ range c = e '' C := by
  obtain ⟨n, b, hb, hset⟩ := L.exists_bands
  obtain ⟨γ, hγ, hγp, hγd, hγi, rfl⟩ :=
    Skein.exists_curves_of_prod_Icc_eq_bandSet hb (hL.symm.trans hset) one_ne_zero
  obtain ⟨i, hi⟩ := exists_eq_range_of_isPreconnected (fun i => (hγ i).continuous) hγp
    (fun i k s t h => (hγi i k s t h).1) hCc hCne
  refine ⟨e ∘ γ i, ⟨contMDiff_iff_contDiff.1 (he.contMDiff.comp (hγ i)),
    fun t => congrArg e (hγp i t), fun s t h => ?_, fun t h => ?_⟩, by rw [range_comp, hi]⟩
  · obtain ⟨-, k, hk⟩ := hγi i i s t (hei h)
    exact ⟨k, by simpa using hk⟩
  · have hd : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (e ∘ γ i) t = 0 := by
      rw [mfderiv_eq_fderiv]
      ext
      exact h
    rw [mfderiv_comp t ((he (γ i t)).contMDiffAt.mdifferentiableAt (by simp))
      ((hγ i).mdifferentiable (by simp) t)] at hd
    have hinj : Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) e (γ i t)) :=
      ((he (γ i t)).mfderivToContinuousLinearEquiv (by simp)).injective
    exact hγd i t (ContinuousLinearMap.ext fun w => hinj (by
      simpa using DFunLike.congr_fun hd w))

/-- A petal is drawn as one smooth loop without a logarithm of the distance from its middle. -/
theorem exists_isLoop_petal {M : Canon.PlanarMatching 0 (petalSize fun _ : Fin 1 => 1)}
    {C₀ : Set (ℝ × ℝ)} {x : Fin (petalSize fun _ : Fin 1 => 1) → ℝ}
    (hpic : Canon.BHMVPlanar.IsPetalPicture (fun _ : Fin 1 => 1) x M 0 C₀)
    {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ} (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hγp : ∀ i, Periodic (γ i) 1) (hγd : ∀ i t, deriv (γ i) t ≠ 0)
    (hγi : ∀ i k s t, γ i s = γ k t → i = k ∧ ∃ l : ℤ, t = s + l)
    (hN : C₀ = ⋃ i, range (γ i)) :
    ∃ c : ℝ → ℂ, Canon.PlaneCurves.IsLoop c ∧ range c = equivRealProdCLM ⁻¹' C₀ := by
  obtain ⟨lo, hlow⟩ := hpic.low
  obtain ⟨K, O, hT, hKs, -, -, -, -⟩ := hlow.exists_pieces
  obtain ⟨H, hH, hHs, -⟩ := hpic.high 0
  obtain ⟨-, hHc, hHl, hHr, -⟩ := hHs 0
  have hsub : C₀ ⊆ ⋃ z, (K z ∪ H 0) := fun q hq => by
    rcases hpic.subset hq with h | h
    · rcases hT.subset (show q ∈ C₀ ∩ _ from ⟨hq, h⟩) with h | h
      · obtain ⟨z, hz⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨z, .inl hz⟩
      · obtain ⟨o, -⟩ := mem_iUnion.1 h
        exact o.elim0
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hH.subset (show q ∈ C₀ ∩ _ from ⟨hq, hj⟩))
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact mem_iUnion.2 ⟨Sum.inr (Canon.BHMVPlanar.leftLeg ⟨0, 0⟩), .inr hi⟩
  have hall : C₀ = ⋃ z, (K z ∪ H 0) := by
    refine hsub.antisymm (iUnion_subset fun z => union_subset ?_ ?_)
    · exact fun q hq => (hT.symm.subset (.inl (mem_iUnion.2 ⟨z, hq⟩))).1
    · exact fun q hq => (hH.symm.subset (mem_iUnion.2 ⟨(0 : Fin 1), hq⟩)).1
  have hne : C₀.Nonempty := ⟨_, hall.symm.subset (mem_iUnion.2
    ⟨Sum.inr (Canon.BHMVPlanar.leftLeg ⟨0, 0⟩), .inr hHl⟩)⟩
  have hcon : IsPreconnected C₀ := by
    rw [hall]
    refine isPreconnected_iUnion ⟨_, mem_iInter.2 fun z => .inr hHl⟩ fun z => ?_
    rcases z with r | r
    · exact r.elim0
    obtain ⟨p, hp | hp⟩ := Canon.BHMVPlanar.exists_eq_leg r <;>
      obtain ⟨j, i⟩ := p <;> obtain rfl : j = 0 := Subsingleton.elim _ _ <;>
      obtain rfl : i = 0 := Subsingleton.elim _ _
    · exact IsPreconnected.union _ (hKs (Sum.inr r)).2.2.1 (hp ▸ hHl)
        (hKs _).2.1.isPreconnected hHc.isPreconnected
    · exact IsPreconnected.union _ (hKs (Sum.inr r)).2.2.1 (hp ▸ hHr)
        (hKs _).2.1.isPreconnected hHc.isPreconnected
  subst hN
  obtain ⟨i, hi⟩ := exists_eq_range_of_isPreconnected (fun i => (hγ i).continuous) hγp
    (fun i k s t h => (hγi i k s t h).1) hcon hne
  refine ⟨equivRealProdCLM.symm ∘ γ i, ⟨equivRealProdCLM.symm.contDiff.comp (hγ i),
    fun t => by simp only [comp_apply, hγp i t],
    fun s t h => (hγi i i s t (equivRealProdCLM.symm.injective h)).2, fun t h => ?_⟩, ?_⟩
  · refine hγd i t (equivRealProdCLM.symm.injective ?_)
    rw [map_zero, ← h]
    exact ((equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      ((hγ i).differentiable (by simp) t).hasDerivAt).deriv).symm
  · rw [range_comp, ← hi]
    exact equivRealProdCLM.symm.toEquiv.image_eq_preimage_symm _

omit [T2Space F] in
/-- An annulus onto which a loop retracts is the plane less the middle of the hole. -/
theorem exists_embedding_punctured (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 1)))
    (o : Manifold.Orientation (𝓡 2) F) :
    ∃ e : F → ℂ, IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e ∧ Injective e ∧
      range e = {(petalCentre (0 : Fin 1) : ℂ)}ᶜ ∧ o.Preserves PlanarDomain.planeOrientation e := by
  obtain ⟨P, e₀, -, he₀i, he₀r, he₀, he₀o⟩ :=
    Standardisation.Extraction.exists_planar_embedding hF o
  set c : ℂ := (petalCentre (0 : Fin 1) : ℂ)
  set v : ℂ := c - P 0
  let θ : ℂ ≃ₘ[ℝ] ℂ :=
    ⟨Equiv.addRight v, (contDiff_id.add contDiff_const).contMDiff,
      (contDiff_id.add contDiff_const).contMDiff⟩
  refine ⟨θ ∘ e₀, fun x => IsLocalDiffeomorphAt.comp (hf := he₀ x)
    (hg := θ.isLocalDiffeomorph (e₀ x)), θ.injective.comp he₀i, ?_, fun x => ?_⟩
  · rw [range_comp, he₀r]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩ h
      refine hw ⟨0, ?_⟩
      have : w + v = c := h
      linear_combination -this
    · intro hz
      refine ⟨z - v, fun ⟨i, hi⟩ => hz ?_, sub_add_cancel z v⟩
      rw [Subsingleton.elim i 0] at hi
      show z = c
      linear_combination -hi
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
        rw [show (θ : ℂ → ℂ) = fun z => z + v from rfl, fderiv_add_const, fderiv_fun_id]
        simp [ContinuousLinearMap.det]))
      (he₀o x) (θ.mdifferentiable (by simp) _) ((he₀ x).contMDiffAt.mdifferentiableAt (by simp))

omit [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] in
/-- Where the surface is the plane less a point, the distance from it has no logarithm. -/
theorem not_hasLogOn_univ {e : F → ℂ} (hemb : Topology.IsEmbedding e) {c : ℂ}
    (her : range e = {c}ᶜ) : ¬ HasLogOn (fun x => e x - c) univ := by
  intro hlog
  obtain ⟨x₀, -⟩ : c + 1 ∈ range e := by rw [her]; simp
  have : Nonempty F := ⟨x₀⟩
  have hinv : ContinuousOn (invFun e) (range e) := by
    rw [hemb.toIsInducing.continuousOn_iff]
    refine continuousOn_id.congr ?_
    rintro _ ⟨x, rfl⟩
    simp only [comp_apply, leftInverse_invFun hemb.injective x, id]
  have hmem : ∀ z ∈ Metric.sphere c 1, z ∈ range e := fun z hz => by
    rw [her]
    rintro rfl
    simp at hz
  have h2 : HasLogOn (fun z => (z - c) ^ (1 : ℤ)) (Metric.sphere c 1) :=
    (hlog.comp (g := invFun e) (hinv.mono hmem) (mapsTo_univ _ _)).congr fun z hz => by
      simp only [zpow_one, invFun_eq (hmem z hz)]
  exact one_ne_zero (ContinuousLog.eq_zero_of_hasLogOn_zpow_sphere one_pos h2)

variable (o) in
/-- The loop coloured `1` has the vector of a petal. -/
theorem transferVector_loopState {e : F → ℂ} (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e)
    (hei : Injective e) (her : range e = {(petalCentre (0 : Fin 1) : ℂ)}ᶜ)
    {M : Canon.PlanarMatching 0 (petalSize fun _ : Fin 1 => 1)}
    {ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion 1}
    (hψ : Canon.IsOrientationPreserving o.toOther
      (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion 1)) ψ)
    (hψK : ∀ x, e x ∈ equivRealProdCLM ⁻¹'
        (Canon.BHMVPlanar.petalNet (fun _ : Fin 1 => 1) M ∪ Canon.BHMVPlanar.lowCircles 0) →
      (ψ x : ℝ × ℝ) = equivRealProdCLM (e x))
    (A : ℂˣ) {δ : ℂ} (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) {C : Set F}
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1)
    (hCc : IsPreconnected C) (hCne : C.Nonempty)
    (hCl : ¬ HasLogOn (fun x => e x - (petalCentre (0 : Fin 1) : ℂ)) C) :
    transferVector ψ o hψ A (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L) =
      Submodule.Quotient.mk (Canon.BHMVPlanar.petalVector A δ (fun _ : Fin 1 => 1)
        (Canon.TL.diagram δ M)) := by
  set c : ℂ := (petalCentre (0 : Fin 1) : ℂ)
  set C₀ := Canon.BHMVPlanar.petalNet (fun _ : Fin 1 => 1) M ∪ Canon.BHMVPlanar.lowCircles 0
  obtain ⟨n, γ, hγ, hγp, hγd, hγi, hγm, hN⟩ :=
    Canon.BHMVPlanar.exists_planeCurves_petalNet (fun _ : Fin 1 => 1) M 0 le_rfl
  have hpic := Canon.BHMVPlanar.isPetalPicture_petalNet (fun _ : Fin 1 => 1) M 0 le_rfl
  obtain ⟨c₁, hloop₁, hc₁⟩ := exists_isLoop_of_framedLink he hei hL hCc hCne
  obtain ⟨c₀, hloop₀, hc₀⟩ := exists_isLoop_petal hpic hγ hγp hγd hγi hN
  have hec : Continuous e := he.contMDiff.continuous
  have hemb : Topology.IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap hec hei he.isLocalHomeomorph.isOpenMap
  have hmem₀ : ∀ z ∈ range c₀, z ∈ range e := fun z hz => by
    rw [hc₀, mem_preimage] at hz
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hN.subset hz)
    rw [her]
    rintro (rfl : z = c)
    have := hγm i t
    rw [ht, Canon.BHMVPlanar.mem_planarRegion_iff_norm] at this
    have := this.2 0
    simp [c] at this
    linarith
  have hm : ∀ y ∈ C, e y ∈ range c₁ := fun y hy => hc₁.symm.subset (mem_image_of_mem e hy)
  obtain ⟨H, hH, hH0, hHne, hH1, hHim⟩ := hloop₁.exists_homotopy_of_not_hasLogOn hloop₀ (p := c)
    (fun t => by
      obtain ⟨x, -, hx⟩ := hc₁.subset (mem_range_self t)
      exact hx ▸ her.subset (mem_range_self x))
    (fun t => her.subset (hmem₀ _ (mem_range_self t)))
    (fun hlog => hCl ((hlog.comp (g := e) hec.continuousOn hm).congr fun _ _ => rfl))
    (by rw [hc₀]; exact hpic.not_hasLogOn)
  have : Nonempty F := ⟨hCne.some⟩
  have hin : ∀ u, ∀ x ∈ C, H (u, e x) ∈ range e := fun u x hx => by
    rw [her]
    exact hHne u _ (hm x hx)
  obtain ⟨L₀, -, hL₀, -, -⟩ :=
    Canon.BHMVPlanar.exists_framedLink_transferVector_eq o ψ hψ A hγ hγp hγd hγi hγm
  rw [← hN] at hL₀
  have hset₀ : {x : F | (ψ x : ℝ × ℝ) ∈ C₀} = e ⁻¹' range c₀ := by
    rw [hc₀]
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hmem₀ (equivRealProdCLM.symm (ψ x : ℝ × ℝ))
        (hc₀.symm.subset (by simpa [C₀] using hx))
      have hyK : e y ∈ equivRealProdCLM ⁻¹' C₀ := by rw [hy]; simpa using hx
      have : ψ y = ψ x := Subtype.ext (by rw [hψK y hyK, hy]; simp)
      rw [← ψ.injective this]
      exact hyK
    · intro hx
      show (ψ x : ℝ × ℝ) ∈ C₀
      rw [hψK x hx]
      exact hx
  have hinv : ContinuousOn (invFun e) (range e) := by
    rw [hemb.toIsEmbedding.toIsInducing.continuousOn_iff]
    refine continuousOn_id.congr ?_
    rintro _ ⟨x, rfl⟩
    simp only [comp_apply, leftInverse_invFun hei x, id]
  rw [WRT.homotopyInvariant o ℂ A hL hL₀ (φ := fun q => invFun e (H (q.1, e q.2)))
      (hinv.comp (hH.comp (continuous_fst.prodMk (hec.comp continuous_snd))).continuousOn
        fun q hq => hin q.1 q.2 hq.2)
      (fun x hx => by rw [hH0 _ (hm x hx), leftInverse_invFun hei x])
      (fun x hx x' hx' h => hei (hH1 (hm x hx) (hm x' hx')
        ((invFun_eq (hin 1 x hx)).symm.trans ((congrArg e h).trans (invFun_eq (hin 1 x' hx'))))))
      ?_,
    Canon.BHMVPlanar.transferVector_mk_of_isPetalPicture o ψ hψ le_rfl A hδA hpic hL₀,
    pow_zero, one_smul]
  rw [hset₀, ← hHim, hc₁, image_image]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (invFun_eq (hin 1 x hx)).symm⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    simp only at h ⊢
    rw [h, leftInverse_invFun hei y]

variable (o) in
/-- Without strands the state is empty and its vector is that of the empty petals. -/
theorem transferVector_emptyState
    {ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion 1}
    (hψ : Canon.IsOrientationPreserving o.toOther
      (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion 1)) ψ)
    (A : ℂˣ) {δ : ℂ} (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
    {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hL : (L : Set (F × ℝ)) = ∅)
    {a : Fin 1 → ℕ} (ha : ∀ t, a t = 0) (M : Canon.PlanarMatching 0 (petalSize a)) :
    transferVector ψ o hψ A (Skein.SkeinModule.mk (Skein.thickenedOrientation o) ℂ A L) =
      Submodule.Quotient.mk (Canon.BHMVPlanar.petalVector A δ a (Canon.TL.diagram δ M)) := by
  have : IsEmpty (Fin (petalSize a)) := by
    rw [show petalSize a = 0 by simp [petalSize, ha]]
    infer_instance
  have hpic : Canon.BHMVPlanar.IsPetalPicture a isEmptyElim M 0 ∅ :=
    { injective := fun i => isEmptyElim i
      side := fun p => absurd p.2.isLt (by simp [ha])
      loops := ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        (iUnion_of_empty _).symm⟩
      subset := empty_subset _
      low := ⟨-(19 / 10), ⟨⟨fun _ => ∅, fun _ => ∅, by simp,
        fun z => z.elim Fin.elim0 isEmptyElim, fun i => i.elim0,
        fun z => z.elim Fin.elim0 isEmptyElim, fun z => z.elim Fin.elim0 isEmptyElim,
        fun i => i.elim0⟩⟩⟩
      high := fun j => ⟨fun _ => ∅, by simp, fun i => absurd i.isLt (by simp [ha]),
        fun i => absurd i.isLt (by simp [ha])⟩ }
  rw [Canon.BHMVPlanar.transferVector_mk_of_isPetalPicture o ψ hψ le_rfl A hδA hpic
    (L := L) (by rw [hL]; simp), pow_zero, one_smul]

/-- **The standard model of a single loop.** -/
theorem hasStandardModel_of_isLollipopTree_one {nV nE m : ℕ}
    {G : StripGraph F nV nE} {loop : Fin 1 → Fin nE} (hG : IsClosedLollipopTree G loop) (A : ℂˣ)
    {δ : ℂ} (hδA : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hδ0 : δ ≠ 0) :
    HasStandardModel G loop o A m δ hδ0 := by
  classical
  obtain ⟨hF, hret, hshape⟩ := hG
  obtain ⟨-, rfl, rfl⟩ : 1 = 1 ∧ nV = 1 ∧ nE = 1 :=
    hshape.2.2.resolve_right fun h => by omega
  obtain ⟨e, he, hei, her, heo⟩ := exists_embedding_punctured hF o
  have hec : Continuous e := he.contMDiff.continuous
  have hemb : Topology.IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap hec hei he.isLocalHomeomorph.isOpenMap
  have hsize : petalSize (fun _ : Fin 1 => 1) = 1 + 1 := by simp [petalSize]
  set M : Canon.PlanarMatching 0 (petalSize fun _ : Fin 1 => 1) :=
    (Canon.PlanarMatching.nestedCup 1).cast rfl hsize.symm
  obtain ⟨n, γ, hγ, hγp, -, -, hγm, hN⟩ :=
    Canon.BHMVPlanar.exists_planeCurves_petalNet (fun _ : Fin 1 => 1) M 0 le_rfl
  have hK : IsCompact (equivRealProdCLM ⁻¹' (Canon.BHMVPlanar.petalNet (fun _ : Fin 1 => 1) M ∪
      Canon.BHMVPlanar.lowCircles 0)) := by
    rw [hN]
    exact equivRealProdCLM.toHomeomorph.isCompact_preimage.2 (isCompact_iUnion fun i =>
      (hγp i).compact_of_continuous one_ne_zero (hγ i).continuous)
  obtain ⟨ψ, hψ, hψK⟩ := Canon.BHMVPlanar.exists_diffeomorph_planarRegion (g := 1) he hei
    (her.trans (by rw [range_unique]; rfl)) heo hK (by
      rw [equivRealProdCLM.surjective.image_preimage, hN]
      exact iUnion_subset fun i => range_subset_iff.2 (hγm i))
  obtain ⟨E, hE⟩ := exists_treeColourings_one (m := m) (p := 2 * m + 1) hshape rfl
  have hleaf : ∀ σ : lollipopColourings G loop (2 * m + 1), ∀ t : Fin 1,
      (E σ).1.2.leafColour t = 0 := fun σ t => by
    rw [(hE σ).2.1, Subsingleton.elim t 0]
    simp [Canon.ColourTree.leafColour]
  refine ⟨ψ, hψ, .leaf, Equiv.refl _, E, rfl, fun σ => ⟨fun t => ?_, fun t => ?_⟩,
    fun i z hz => ?_, fun σ y hy => ?_⟩
  · rw [Subsingleton.elim t 0]
    exact (hE σ).1
  · rw [hleaf, Subsingleton.elim (Equiv.refl _ t) 0, (hE σ).2.2]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 : (Pi.single (loop 0) 1 : Fin 1 → ℕ) 0 = 1 := by
      have h : loop 0 = 0 := Subsingleton.elim _ _
      rw [h, Pi.single_eq_same]
    obtain ⟨D, C, L, hC, hLC, rfl⟩ := exists_state_of_isColouredSkein (fun k => by
      rw [Subsingleton.elim k 0, h1]) hz
    obtain ⟨hCc, hCne, hCl⟩ := not_hasLogOn_loopState hret h1 hC
      (f := fun x => e x - (petalCentre (0 : Fin 1) : ℂ)) (hec.sub continuous_const)
      (fun x => sub_ne_zero.2 (her.subset (mem_range_self x)))
      (not_hasLogOn_univ hemb.toIsEmbedding her)
    rw [transferVector_loopState o he hei her hψ hψK A hδA hLC hCc hCne hCl,
      ← stableClose_cup hδ0 hsize M, loopVector, Canon.BHMVPlanar.rowVector,
      show (Equiv.refl (Fin 1)).symm 0 = 0 from rfl,
      show (Pi.single (0 : Fin 1) 1 : Fin 1 → ℕ) = fun _ => 1 from funext fun t => by
        rw [Subsingleton.elim t 0, Pi.single_eq_same]]
    rfl
  · have h0 : ∀ k, halfStickColouring G loop σ.1 k = 0 := fun k => by
      rw [Subsingleton.elim k (loop 0), halfStickColouring_loop hshape, (hE σ).2.2]
    obtain ⟨D, C, L, hC, hLC, rfl⟩ := exists_state_of_isColouredSkein (fun k => by simp [h0 k]) hy
    have hnone : ∀ k, IsEmpty (Fin (halfStickColouring G loop σ.1 k)) := fun k => by
      rw [h0 k]; infer_instance
    have hempty : C = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      rcases hC.1 hx with h | h
      · obtain ⟨v, hv⟩ := mem_iUnion.1 h
        obtain ⟨h, -, -, -, -, i, -⟩ := hC.2.2.2 v x ⟨hx, hv⟩
        exact (hnone h.1).elim i
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h
        obtain ⟨i, -⟩ := hC.2.2.1 k x ⟨hx, hk⟩
        exact (hnone k).elim (i.elim id id)
    have ha : ∀ t, ((E σ).halfLoops t : ℕ) = 0 := fun t => by
      show (E σ).1.2.leafColour t / 2 = 0
      rw [hleaf σ t]
    have hsize₀ : petalSize (fun t => ((E σ).halfLoops t : ℕ)) = 0 := by simp [petalSize, ha]
    rw [transferVector_emptyState o hψ A hδA (L := L) (by rw [hLC, hempty]; simp) ha
      ((Canon.PlanarMatching.id 0).cast rfl hsize₀.symm), treeVector,
      ← stableClose_one hδ0 hsize₀ ((Canon.PlanarMatching.id 0).cast rfl hsize₀.symm)]
    refine congrArg Submodule.Quotient.mk (congrArg _ (congrArg _ ?_))
    rw [(hE σ).2.1]
    simp [Canon.StrandShift.stickForks, Canon.StrandShift.treeFork,
      Canon.StrandShift.forkOf, Canon.StrandShift.fork, Canon.ColourTree.leafColour,
      Canon.BHMVPlanar.loopsExt, ha]

end WRT

end
