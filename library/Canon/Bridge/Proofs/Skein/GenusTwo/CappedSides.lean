/-
The sides of a separating curve of a closed surface of genus two.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CapRegion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSideHomology
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AsymptoticFaithfulness.TorusCentre
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Surface.PuncturedTorus
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# The sides of a separating curve of the closed surface of genus two

Cut and cap a connected closed surface of Euler characteristic `-2` along a separating curve: the
two pieces have characteristics with sum `0`, and a piece which holds a curve with connected
complement has characteristic at most `0`.  So if neither side is a plane both pieces are tori,
and each side is a once-punctured torus.

## Main results

* `Skein.plane_or_puncturedTorus_of_areSides`: a plane on one side, or a punctured torus.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace Canon

noncomputable section

namespace Skein

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
  {e : ℝ × ℝ → S.carrier} {U V : Set S.carrier}

/-- A curve in an open part of a surface is a curve of the part. -/
private theorem exists_curve_opens {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] (W : Opens M) (δ : SimpleClosedCurve (𝓡 2) M)
    (h : δ.range ⊆ W) :
    ∃ δ' : SimpleClosedCurve (𝓡 2) W, δ'.range = Subtype.val ⁻¹' δ.range := by
  let g : ℝ → W := fun t => ⟨δ t, h ⟨t, rfl⟩⟩
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ g := fun t =>
    (ContMDiffAt.subtypeVal_comp_iff W g t).1 (δ.contMDiff_toFun t)
  refine ⟨{ toFun := g, contMDiff_toFun := hg, periodic := fun t => Subtype.ext (δ.periodic t),
            injective_mod := fun s t e => δ.injective_mod s t (congrArg Subtype.val e),
            immersion := fun t h0 => δ.immersion t ?_ }, ?_⟩
  · have hc := mfderiv_comp t ((W.isLocalDiffeomorph_val (g t)).mdifferentiableAt (n := ∞)
      (by simp)) ((hg t).mdifferentiableAt (by simp))
    exact ((congrArg (fun L => L (1 : ℝ)) hc).trans
      (congrArg (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : W → M) (g t)) h0)).trans (map_zero _)
  · ext x
    exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩, fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩

/-- A component of the capped surface which is a side with a cap, the side holding a curve which
does not separate it, has Euler characteristic at most zero. -/
private theorem eulerChar_le_zero (c : γ.CutAndCap) {W : Set S.carrier} (hWγ : W ⊆ γ.rangeᶜ)
    {p : c.surface.carrier}
    (hcl : p ∈ closure (c.toFun '' W)) (hp : p ∉ c.toFun '' W) {P : Opens c.surface.carrier}
    (hP : IsClosed (P : Set c.surface.carrier))
    (hPW : (P : Set c.surface.carrier) = insert p (c.toFun '' W))
    [ConnectedSpace (c.surface.part P hP).carrier] {δ : SimpleClosedCurve (𝓡 2) S.carrier}
    (hδ : δ.range ⊆ W) (hδc : IsPreconnected (W \ δ.range)) {χ : ℤ}
    (hχ : HasEulerChar (c.surface.part P hP).carrier χ) : χ ≤ 0 := by
  have : Nonempty S.carrier := ⟨δ 0⟩
  have hop : IsOpen γ.rangeᶜ := γ.isCompact_range.isClosed.isOpen_compl
  obtain ⟨η, hη⟩ := δ.exists_range_eq_image (f := c.toFun) (fun y hy =>
    isLocalDiffeomorphAt_of_injOn hop c.contMDiffOn_toFun c.leftInvOn.injOn
      (fun z hz => (c.preservesOrientationAt z hz).bijective) (hWγ (hδ hy)))
    (c.leftInvOn.injOn.mono (hδ.trans hWγ))
  have hηW : η.range ⊆ c.toFun '' W := hη ▸ image_mono hδ
  obtain ⟨η', hη'⟩ := exists_curve_opens P η (hηW.trans (hPW ▸ subset_insert _ _))
  have hpη : p ∉ η.range := fun h => hp (hηW h)
  have hA : IsPreconnected ((P : Set c.surface.carrier) \ η.range) := by
    refine (hδc.image c.toFun (c.contMDiffOn_toFun.continuousOn.mono
      (sdiff_subset.trans hWγ))).subset_closure ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨hPW ▸ Or.inr ⟨x, hx.1, rfl⟩, fun h => hx.2 ?_⟩
      obtain ⟨y, hy, hyx⟩ := hη ▸ h
      exact c.leftInvOn.injOn (hWγ (hδ hy)) (hWγ hx.1) hyx ▸ hy
    · rintro y ⟨hy, hyη⟩
      rcases hPW ▸ hy with rfl | ⟨x, hx, rfl⟩
      · refine mem_closure_iff.2 fun O hO hyO => ?_
        obtain ⟨_, ⟨hzO, hzη⟩, x, hx, rfl⟩ := mem_closure_iff.1 hcl (O ∩ η.rangeᶜ)
          (hO.inter η.isCompact_range.isClosed.isOpen_compl) ⟨hyO, hpη⟩
        exact ⟨_, hzO, x, ⟨hx, fun h => hzη (hη ▸ ⟨x, h, rfl⟩)⟩, rfl⟩
      · exact subset_closure ⟨x, ⟨hx, fun h => hyη (hη ▸ ⟨x, h, rfl⟩)⟩, rfl⟩
  have hcut : IsCutSystem ![η'] := by
    refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij, ?_, ?_⟩
    all_goals rw [show (⋃ i, (![η'] i).range) = Subtype.val ⁻¹' η.range by simp [iUnion_const, hη']]
    · exact ⟨⟨p, hPW.superset (mem_insert _ _)⟩, hpη⟩
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      convert hA using 1
      ext x
      simp [and_comm]
  have h := IsCutSystem.eulerChar_le hχ hcut
  omega

/-- Translation of the torus by a point. -/
private def translate (a : Torus) : Torus ≃ₘ⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus where
  toFun x := (x.1 * a.1, x.2 * a.2)
  invFun x := (x.1 * a.1⁻¹, x.2 * a.2⁻¹)
  left_inv _ := Prod.ext (mul_inv_cancel_right _ _) (mul_inv_cancel_right _ _)
  right_inv _ := Prod.ext (inv_mul_cancel_right _ _) (inv_mul_cancel_right _ _)
  contMDiff_toFun := (contMDiff_fst.mul contMDiff_const).prodMk (contMDiff_snd.mul contMDiff_const)
  contMDiff_invFun :=
    (contMDiff_fst.mul contMDiff_const).prodMk (contMDiff_snd.mul contMDiff_const)

/-- A closed surface of Euler characteristic zero which maps, less one point, to a surface by an
injective local diffeomorphism gives a punctured torus in that surface. -/
private theorem exists_puncturedTorus_map {X : ClosedOrientedManifold 2} [ConnectedSpace X.carrier]
    (hX : HasEulerChar X.carrier 0) (p : X.carrier) {g : X.carrier → S.carrier}
    (hg : ∀ y ≠ p, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ g y) (hinj : InjOn g {p}ᶜ) :
    ∃ f : Surface.puncturedTorus → S.carrier, ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ f ∧
      Injective f ∧ (∀ x, Bijective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) f x)) ∧
      Set.range f = g '' {p}ᶜ := by
  obtain ⟨k, -⟩ := StandardSurface.exists_diffeomorph_of_isSurfaceOfType FlatTorus.orientedTorus
    (g := 1) (isSurfaceOfType_circle_prod.of_homeomorph circleProdHomeomorph.symm)
  have : ConnectedSpace FlatTorus.orientedTorus.carrier :=
    circleProdHomeomorph.symm.surjective.connectedSpace circleProdHomeomorph.symm.continuous
  have hT : HasEulerChar FlatTorus.orientedTorus.carrier 0 := by
    simpa using (StandardSurface.hasEulerChar_surface 1).of_homeomorph k.toHomeomorph.symm
  obtain ⟨d₀, -⟩ := StandardSurface.exists_diffeomorph_of_hasEulerChar hX hT
  let d : X.carrier ≃ₘ⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Torus := d₀.trans FlatTorus.torusDiffeomorph
  let τ := (translate (d p)).trans d.symm
  have hτp : τ 1 = p := by
    change d.symm (1 * (d p).1, 1 * (d p).2) = p
    rw [one_mul, one_mul]
    exact d.symm_apply_apply p
  have hne : ∀ x : Surface.puncturedTorus, τ x.1 ≠ p := fun x h =>
    x.2 (τ.injective (h.trans hτp.symm))
  have hl : ∀ x : Surface.puncturedTorus,
      IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ (fun x => g (τ x.1)) x := fun x =>
    ((Surface.puncturedTorus.isLocalDiffeomorph_val x).comp (K := 𝓡 2) (P := X.carrier)
      (τ.isLocalDiffeomorph _)).comp (K := 𝓡 2) (P := S.carrier) (hg _ (hne x))
  refine ⟨fun x => g (τ x.1), fun x => (hl x).contMDiffAt, fun x x' h =>
    Subtype.ext (τ.injective (hinj (hne x) (hne x') h)),
    fun x => ((hl x).mfderivToContinuousLinearEquiv (by simp)).bijective, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hne x, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨τ.symm y, fun h => hy ?_⟩, congrArg g (τ.apply_symm_apply y)⟩
    rw [mem_singleton_iff, ← hτp, ← h, τ.apply_symm_apply]

/-- **The sides of a separating curve in genus two.**  On a connected closed oriented surface of
Euler characteristic `-2` one of the two sides of a curve is a plane, or the positive one is a
once-punctured torus. -/
theorem plane_or_puncturedTorus_of_areSides [ConnectedSpace S.carrier]
    (hs : γ.AreSides e U V) (hχ : HasEulerChar S.carrier (-2)) :
    (∃ φ : EuclideanSpace ℝ (Fin 2) → S.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ ∧
      Injective φ ∧ (Set.range φ = U ∨ Set.range φ = V)) ∨
    ∃ f : Surface.puncturedTorus → S.carrier, ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ f ∧
      Injective f ∧ (∀ x, Bijective (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) f x)) ∧
      Set.range f = U := by
  have hUγ : U ⊆ γ.rangeᶜ := hs.union_eq ▸ subset_union_left
  have hVγ : V ⊆ γ.rangeᶜ := hs.union_eq ▸ subset_union_right
  have hside : ∀ {W W' : Set S.carrier}, IsOpen W → IsOpen W' → IsConnected W → W'.Nonempty →
      Disjoint W W' → W ∪ W' = γ.rangeᶜ → ∃ z ∉ γ.range, connectedComponentIn γ.rangeᶜ z = W ∧
        ¬ connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range := by
    intro W W' hW hW' hWc ⟨w, hw⟩ hd heq
    obtain ⟨z, hz⟩ := hWc.nonempty
    have hWγ : W ⊆ γ.rangeᶜ := heq ▸ subset_union_left
    have hzW : connectedComponentIn γ.rangeᶜ z = W := by
      refine Subset.antisymm ?_ (hWc.isPreconnected.subset_connectedComponentIn hz hWγ)
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hW hW' hd
        (heq.symm ▸ connectedComponentIn_subset _ _) ⟨z, mem_connectedComponentIn (hWγ hz), hz⟩
    refine ⟨z, hWγ hz, hzW, fun h => ?_⟩
    rw [hzW, PreconnectedSpace.connectedComponent_eq_univ] at h
    rcases h (mem_univ w) with h | h
    · exact disjoint_left.1 hd h hw
    · exact (heq.subset (Or.inr hw)) h
  obtain ⟨z₁, hz₁, hU, hn₁⟩ := hside hs.isOpen_left hs.isOpen_right hs.isConnected_left
    hs.isConnected_right.nonempty hs.disjoint hs.union_eq
  obtain ⟨z₂, hz₂, hV, hn₂⟩ := hside hs.isOpen_right hs.isOpen_left hs.isConnected_right
    hs.isConnected_left.nonempty hs.disjoint.symm ((union_comm V U).trans hs.union_eq)
  rcases γ.plane_or_curve_of_not_subset hz₁ hn₁ with ⟨φ, hφ, hφi, hr⟩ | ⟨δ₁, hδ₁, hc₁⟩
  · exact .inl ⟨φ, hφ, hφi, .inl (hr.trans hU)⟩
  rcases γ.plane_or_curve_of_not_subset hz₂ hn₂ with ⟨φ, hφ, hφi, hr⟩ | ⟨δ₂, hδ₂, hc₂⟩
  · exact .inl ⟨φ, hφ, hφi, .inr (hr.trans hV)⟩
  rw [hU] at hδ₁ hc₁
  rw [hV] at hδ₂ hc₂
  refine .inr ?_
  obtain ⟨c, hce⟩ := γ.exists_cutAndCap_band hs.isAnnularBand hs.core
  set p := c.disc₁ 0
  set q := c.disc₂ 0
  have hpq : p ≠ q := Set.disjoint_iff_forall_ne.1 c.disjoint_discs ⟨0, rfl⟩ ⟨0, rfl⟩
  have hoff : ∀ {W : Set S.carrier}, W ⊆ γ.rangeᶜ → ∀ x ∈ ({p, q} : Set _), x ∉ c.toFun '' W := by
    rintro W hW x hx ⟨y, hy, rfl⟩
    exact c.mapsTo_toFun (hW hy) hx
  -- each centre is in the closure of its side
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure {0}ᶜ := by
    rw [(dense_compl_singleton 0).closure_eq]
    trivial
  have hclp : p ∈ closure (c.toFun '' U) := by
    refine closure_mono ?_ (image_closure_subset_closure_image
      c.isLocalDiffeomorph_disc₁.contMDiff.continuous ⟨0, h0, rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨⟨r, hr, h⟩, -⟩ := c.disc_eq_toFun_band hv
    exact ⟨_, hs.pos_subset ⟨r, ⟨trivial, hr⟩, rfl⟩, (hce ▸ h).symm⟩
  have hclq : q ∈ closure (c.toFun '' V) := by
    refine closure_mono ?_ (image_closure_subset_closure_image
      c.isLocalDiffeomorph_disc₂.contMDiff.continuous ⟨0, h0, rfl⟩)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨-, r, hr, h⟩ := c.disc_eq_toFun_band hv
    exact ⟨_, hs.neg_subset ⟨r, ⟨trivial, hr⟩, rfl⟩, (hce ▸ h).symm⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) c.surface.carrier
  have hcomp : ∀ {z : S.carrier} {W : Set S.carrier} {x : c.surface.carrier}, z ∉ γ.range →
      ¬ connectedComponent z ⊆ connectedComponentIn γ.rangeᶜ z ∪ γ.range →
      connectedComponentIn γ.rangeᶜ z = W → x ∈ closure (c.toFun '' W) → x ∉ c.toFun '' W →
      connectedComponent x = insert x (c.toFun '' W) := by
    rintro z W x hz hn rfl hcl hx
    obtain ⟨p', hp', hP'⟩ := c.exists_capped_component hz hn
    have hmem : x ∈ connectedComponent p' :=
      closure_minimal (hP' ▸ subset_insert _ _) isClosed_connectedComponent hcl
    have hxp : x = p' := (hP'.subset hmem).resolve_right hx
    rw [hxp, hP']
  have hP := hcomp hz₁ hn₁ hU hclp (hoff hUγ _ (.inl rfl))
  have hQ := hcomp hz₂ hn₂ hV hclq (hoff hVγ _ (.inr rfl))
  let P : Opens c.surface.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let Q : Opens c.surface.carrier := ⟨connectedComponent q, isOpen_connectedComponent⟩
  have : ConnectedSpace (c.surface.part P isClosed_connectedComponent).carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
  have : ConnectedSpace (c.surface.part Q isClosed_connectedComponent).carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := q))
  have hcover : (P : Set c.surface.carrier) ∪ Q = univ := eq_univ_of_forall fun y => by
    change y ∈ connectedComponent p ∪ connectedComponent q
    rw [hP, hQ]
    by_cases hy : y ∈ ({p, q} : Set _)
    · rcases hy with rfl | rfl
      exacts [.inl (.inl rfl), .inr (.inl rfl)]
    · rcases hs.union_eq.superset (c.mapsTo_invFun hy) with h | h
      exacts [.inl (.inr ⟨_, h, c.rightInvOn hy⟩), .inr (.inr ⟨_, h, c.rightInvOn hy⟩)]
  have hdisj : Disjoint (P : Set c.surface.carrier) Q := by
    change Disjoint (connectedComponent p) (connectedComponent q)
    rw [hP, hQ, disjoint_left]
    rintro y (rfl | ⟨a, ha, rfl⟩) (h | ⟨b, hb, hab⟩)
    · exact hpq h
    · exact hoff hVγ _ (.inl rfl) ⟨b, hb, hab⟩
    · exact hoff hUγ _ (.inr rfl) ⟨a, ha, h⟩
    · exact disjoint_left.1 hs.disjoint ha
        (c.leftInvOn.injOn (hVγ hb) (hUγ ha) hab ▸ hb)
  obtain ⟨a, ha, -⟩ := (c.surface.part P isClosed_connectedComponent).exists_hasEulerChar
  obtain ⟨b, hb, -⟩ := (c.surface.part Q isClosed_connectedComponent).exists_hasEulerChar
  have hχ' : HasEulerChar c.surface.carrier (-2 + 2) :=
    S.hasEulerChar_add_two_of_cut γ hpq c.contMDiffOn_toFun.continuousOn
      c.contMDiffOn_invFun.continuousOn c.mapsTo_toFun c.mapsTo_invFun c.leftInvOn c.rightInvOn hχ
  have hsum : a + b = -2 + 2 :=
    (HasEulerChar.of_disjoint P.isOpen Q.isOpen hcover hdisj ha hb).unique hχ'
  have ha0 := eulerChar_le_zero c (P := P) hUγ hclp (hoff hUγ _ (.inl rfl)) isClosed_connectedComponent
    hP hδ₁ hc₁ ha
  have hb0 := eulerChar_le_zero c (P := Q) hVγ hclq (hoff hVγ _ (.inr rfl)) isClosed_connectedComponent
    hQ hδ₂ hc₂ hb
  obtain rfl : a = 0 := by omega
  -- the piece on the positive side
  let p' : (c.surface.part P isClosed_connectedComponent).carrier := ⟨p, mem_connectedComponent⟩
  have hPU : ∀ y : (c.surface.part P isClosed_connectedComponent).carrier, y ≠ p' →
      ∃ x ∈ U, c.toFun x = y.1 := fun y hy =>
    (hP.subset y.2).resolve_left fun h => hy (Subtype.ext h)
  obtain ⟨f, hf, hfi, hfd, hfr⟩ := exists_puncturedTorus_map ha p'
    (g := fun y => c.invFun y.1)
    (fun y hy => by
      obtain ⟨x, hx, hxy⟩ := hPU y hy
      exact (P.isLocalDiffeomorph_val y).comp (K := 𝓡 2) (P := S.carrier)
        (c.isLocalDiffeomorphAt_invFun (hxy ▸ c.mapsTo_toFun (hUγ hx))))
    (fun y hy y' hy' h => by
      obtain ⟨x, hx, hxy⟩ := hPU y hy
      obtain ⟨x', hx', hxy'⟩ := hPU y' hy'
      refine Subtype.ext ?_
      simp only [← hxy, ← hxy', c.leftInvOn (hUγ hx), c.leftInvOn (hUγ hx')] at h
      rw [← hxy, ← hxy', h])
  refine ⟨f, hf, hfi, hfd, hfr.trans (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := hPU y hy
    simpa [← hxy, c.leftInvOn (hUγ hx)] using hx
  · intro w hw
    exact ⟨⟨c.toFun w, hP.symm.subset (.inr ⟨w, hw, rfl⟩)⟩,
      fun h => hoff hUγ _ (.inl rfl) ⟨w, hw, congrArg Subtype.val h⟩, c.leftInvOn (hUγ hw)⟩

end Skein
