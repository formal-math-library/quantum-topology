import Canon.Bridge.Proofs.Manifold.Chartwise.ShellSurjective
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# Diffeomorphisms with the fundamental group map of a homeomorphism

The diffeomorphism that `Canon.exists_diffeomorph_matching` builds from a homeomorphism of closed
connected oriented smooth 3-manifolds extends a marked map of two surfaces in the product between
two dual thickened skeleta. The loops of that product fill the fundamental group of the manifold,
so the diffeomorphism has, up to a path between the images of a point, the same map of fundamental
groups as the homeomorphism.

## Main results

* `Canon.exists_diffeomorph_marked`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon

variable {M M' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
  [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']

/-- For a homeomorphism of oriented closed connected smooth 3-manifolds there is a diffeomorphism
which preserves the orientations if the homeomorphism does and has, up to a path between the
images of a point, the same map of fundamental groups. -/
theorem exists_diffeomorph_marked (o : ManifoldOrientation (𝓡 3) M)
    (o' : ManifoldOrientation (𝓡 3) M') (h : M ≃ₜ M') :
    ∃ Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M',
      (IsTopologicallyOrientationPreserving o o' h → IsOrientationPreserving o o' Φ) ∧
        ∃ (z : M) (r : Path (h z) (Φ z)), ∀ c : Path z z,
          ((c.map h.continuous).trans r).Homotopic (r.trans (c.map Φ.continuous)) := by
  classical
  obtain ⟨k, K, hK, hM, φK, hs, hs', hhs, hhs'⟩ := exists_subordinate_complex h
  set T := (lowerThickening hK hM).map φK
  set T' := (upperThickening hK hM).map φK
  obtain ⟨e, heo, her, hek, hpath, hχ, hTn⟩ :
      ∃ e : {x // T.height x = 1 / 2} × ℝ → M, IsOpenEmbedding e ∧
        range e = T.height ⁻¹' Ioo 0 1 ∧
        (∃ g : ℝ → ℝ, StrictMono g ∧ ∀ a t, T.height (e (a, t)) = g t) ∧
        IsPathConnected (T.height ⁻¹' {1 / 2}) ∧
        T.edgeCount + T'.nodeCount = T'.edgeCount + T.nodeCount ∧
        T.nodeCount + 1 ≤ T.edgeCount := exists_dualProduct hK hM φK
  have hl : IsLevelProduct T.height e := ⟨heo, T.height_mem, her, hek⟩
  have hlev := hpath.isConnected
  have hT' : ∀ x, T'.height x = 1 - T.height x := fun x =>
    upperThickening_height hK hM (φK.symm x)
  have hheight : T'.height = 1 - T.height := ContinuousMap.ext hT'
  have : CompactSpace {x // T.height x = 1 / 2} := isCompact_iff_compactSpace.1
    (isClosed_eq T.height.continuous continuous_const).isCompact
  have : ConnectedSpace {x // T.height x = 1 / 2} := Subtype.connectedSpace hlev
  have hl' := hl.map h
  have hu := hl.reverse
  have hu' := hl'.reverse
  -- end surfaces in both products, their side functions and models
  obtain ⟨H, hH⟩ := exists_isEndSurface hl.isOpenEmbedding
  obtain ⟨g, hg⟩ := hH.exists_isSideFunction hl
  obtain ⟨H', hH'⟩ := exists_isEndSurface hl'.isOpenEmbedding
  obtain ⟨g', hg'⟩ := hH'.exists_isSideFunction hl'
  obtain ⟨m⟩ := Chartwise.nonempty_levelModel o hg.smooth
    (by simpa [neg_neg] using (neg_neg g ▸ hg.reverse.isRegularSide hu hH.reverse).regular)
  obtain ⟨m'⟩ := Chartwise.nonempty_levelModel o' hg'.smooth
    (by simpa using (neg_neg g' ▸ hg'.reverse.isRegularSide hu' hH'.reverse).regular)
  let ζ : m.surface.carrier ≃ₜ endZeros e H :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (hg.zeros_eq hl))
  let ζ' : m'.surface.carrier ≃ₜ endZeros (h ∘ e) H' :=
    m'.zeroHomeomorph.trans (Homeomorph.setCongr (hg'.zeros_eq hl'))
  have := Subtype.connectedSpace hH.isConnected_zeros
  have := Subtype.connectedSpace hH'.isConnected_zeros
  have : ConnectedSpace m.surface.carrier := ζ.symm.surjective.connectedSpace ζ.symm.continuous
  have : ConnectedSpace m'.surface.carrier :=
    ζ'.symm.surjective.connectedSpace ζ'.symm.continuous
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := m.surface.carrier)
  -- the two surfaces mapped to the shell
  have hshell : T'.shell = range e := by
    rw [hl.range_eq, GraphThickening.shell, hheight]
    ext x
    simp only [mem_preimage, mem_Ioo, ContinuousMap.sub_apply, ContinuousMap.one_apply]
    constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith
  let θ : range (h ∘ e) ≃ₜ T'.shell := h.symm.subtype fun y => by
    rw [hl'.range_eq, hshell, hl.range_eq]
    rfl
  let p : C(m.surface.carrier, T'.shell) :=
    ⟨fun s => ⟨ζ s, hshell ▸ (ζ s).2.1⟩, by fun_prop⟩
  let p' : C(m'.surface.carrier, T'.shell) :=
    ⟨fun s => θ ⟨ζ' s, (ζ' s).2.1⟩, by fun_prop⟩
  have hp : ∀ x, Bijective (FundamentalGroup.map p x) := fun x => by
    refine (congrArg Bijective (funext fun z => ?_)).mp
      ((fundamentalGroup_map_bijective_of_homeomorph (Homeomorph.setCongr hshell.symm) _).comp
        ((hH.bijective (ζ x)).comp (fundamentalGroup_map_bijective_of_homeomorph ζ x)))
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  have hp' : ∀ x, Bijective (FundamentalGroup.map p' x) := fun x => by
    refine (congrArg Bijective (funext fun z => ?_)).mp
      ((fundamentalGroup_map_bijective_of_homeomorph θ _).comp
        ((hH'.bijective (ζ' x)).comp (fundamentalGroup_map_bijective_of_homeomorph ζ' x)))
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  -- the marked map of the surfaces and the cut systems
  obtain ⟨E', -, -, hcard', hwalk', -⟩ := T'.exists_offTree (by
    rw [show T'.height ⁻¹' {1 / 2} = T.height ⁻¹' {1 / 2} from ext fun x => by
      simp only [mem_preimage, mem_singleton_iff, hT']
      constructor <;> intro hx <;> linarith]
    exact hlev)
  obtain ⟨E, x₁, -, hcard, -, hloop⟩ := T.exists_offTree hlev
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hconn := GraphThickening.isPathConnected_cutShell (E := E)
    (show IsConnected (T.height ⁻¹' Ioo 0 1) from hl.range_eq ▸
      isConnected_range hl.isOpenEmbedding.continuous)
    fun j hj => ⟨x₁, hloop j hj⟩
  have hEE : E.card = E'.card := by omega
  have hmodel : T'.HasHoleModel (T'.cutShell (E' : Set (Fin T'.edgeCount))) fun e => e.1 ∈ E' :=
    upperThickening.hasHoleModel_cutShell_map φK hcard' hwalk'
  obtain ⟨D⟩ := GraphThickening.nonempty_endModel hmodel hp
    (n := 2 * E'.card - 1) (by omega)
  obtain ⟨D'⟩ := GraphThickening.nonempty_endModel hmodel hp'
    (n := 2 * E'.card - 1) (by omega)
  obtain ⟨hS, hS', b, φ, x, q, hb, hd, hc, hnull, hmark⟩ :=
    D.exists_markedMap hmodel (by omega) p p' hp hp' D'
  let θT : T'.shell ≃ₜ T.shell := Homeomorph.setCongr (hshell.trans hl.range_eq)
  obtain ⟨-, c, hcb, hcd, hcc, hcnull⟩ := GraphThickening.exists_cutSystem hconn
    ((θT : C(_, _)).comp p)
    (fun x => by
      refine (congrArg Bijective (funext fun z => ?_)).mp
        ((fundamentalGroup_map_bijective_of_homeomorph θT _).comp (hp x))
      induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl)
    (hEE ▸ hS.le)
  -- the germ extends over both sides
  obtain ⟨ψ, hψ, -, hψφ⟩ := m.exists_isSideGerm m' φ
  obtain ⟨i⟩ : Nonempty (Fin T.edgeCount) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i'⟩ : Nonempty (Fin T'.edgeCount) := ⟨⟨0, by omega⟩⟩
  obtain ⟨ψ₀, h0, h0', hs0, hi0, he0⟩ := exists_lowerExtension_of_marking h hl hH hg hH' hg'
    (GraphThickening.spheresBoundBalls hs hl) (GraphThickening.spheresBoundBalls hhs hl')
    (let ⟨_, _, _, _, x, _, hx⟩ := hs (T.src i); ⟨x, hx⟩) m m' (fun _ => Iff.rfl) hψ.neg
    (φ : C(m.surface.carrier, m'.surface.carrier)) (fun s => hψφ s 0)
    (W := T'.shell) (fun y hy => ((hshell.trans hl.range_eq).subset hy).2) (fun s => rfl)
    (fun s => rfl) q hmark hcb hcd hcc (hEE ▸ hS) fun j => by
      obtain ⟨R, hR, hRn⟩ := hcnull j
      exact ⟨R, hR, hRn⟩
  obtain ⟨ψ₁, h1, h1', hs1, hi1, he1⟩ := exists_lowerExtension_of_marking h hu hH.reverse
    hg.reverse hH'.reverse hg'.reverse
    (hheight ▸ GraphThickening.spheresBoundBalls hs' (e := endReverse e) (hheight ▸ hu))
    (by
      have := GraphThickening.spheresBoundBalls hhs' (e := endReverse (h ∘ e))
        (show IsLevelProduct (T'.height.comp (h.symm : C(M', M))) _ by rw [hheight]; exact hu')
      rw [show (T'.map h).height = T'.height.comp (h.symm : C(M', M)) from rfl, hheight] at this
      exact this)
    (let ⟨_, _, _, _, x, _, hx⟩ := hs' (T'.src i'); ⟨x, hheight ▸ hx⟩) m m'
    (fun _ => neg_eq_zero.symm) hψ.neg.neg (φ : C(m.surface.carrier, m'.surface.carrier))
    (fun s => hψφ s 0) (W := T'.shell) (fun y hy => hheight ▸ hy.2) (fun s => rfl) (fun s => rfl)
    q hmark hb hd hc hS fun j => by
      obtain ⟨R, hR, hRn⟩ := hnull j
      exact ⟨R, hR, hRn.comp_right
        ⟨inclusion fun y hy => hheight.subst (motive := fun f => f y < 1) hy,
          continuous_inclusion _⟩⟩
  obtain ⟨Φ, hsign, hΦ⟩ := Chartwise.exists_diffeomorph_of_sides hg.smooth.continuous
    hg'.smooth.continuous hψ h0 h0' h1 h1' (by simpa using hs0) (by simpa using hi0)
    (by simpa using hs1) (by simpa using hi1) he0
    (show ∀ᶠ y in 𝓝ˢ {y | g y = 0}, ψ₁ y = ψ y by simpa using he1)
  -- orientation
  obtain ⟨γ, δ, hγδ, hone⟩ := exists_transverse_pair (g := E'.card) (by omega) hS'
  obtain ⟨r, hr⟩ := exists_conjugate_comp
    (p' := p'.comp (φ : C(m.surface.carrier, m'.surface.carrier))) q hmark
    (ζ.symm : C(endZeros e H, m.surface.carrier))
    (ζ.symm_apply_apply x) (θ.symm : C(T'.shell, range (h ∘ e)))
  have hΦp : ∀ s, h (p' (φ s) : M) = Φ (p s : M) := fun s => by
    change h (h.symm (ζ' (φ s) : M')) = Φ (ζ s : M)
    rw [h.apply_symm_apply, hΦ _ ((hg.zeros_eq hl).superset (ζ s).2)]
    exact (hψφ s 0).symm
  refine ⟨Φ, fun ho => isOrientationPreserving_of_sides ho Φ hl hH hH' hg hg' m'
    (fun y => (hsign y).1) (fun y => (hsign y).2)
    _ _ (fun y => ?_) (fun y => ?_) r hr γ δ hγδ hone,
    p x, (q.map (h.continuous.comp continuous_subtype_val)).cast rfl (hΦp x).symm, fun cl => ?_⟩
  · change h (ζ (ζ.symm y) : M) = h y
    rw [ζ.apply_symm_apply]
  · change h (h.symm (ζ' (φ (ζ.symm y)) : M')) = Φ y
    rw [h.apply_symm_apply, hΦ y ((hg.zeros_eq hl).superset y.2)]
    conv_rhs => rw [← ζ.apply_symm_apply y]
    exact (hψφ _ 0).symm
  -- a loop of the manifold comes from the surface, where the marking holds
  · have key : ∀ {a b b' : M'}, b' = b → ∀ {P Q : Path a b}, P.Homotopic Q →
        ∀ {P' Q' : Path a b'}, (∀ u, P' u = P u) → (∀ u, Q' u = Q u) → P'.Homotopic Q' := by
      rintro a b b' rfl P Q hPQ P' Q' h1 h2
      rwa [show P' = P from Path.ext (funext h1), show Q' = Q from Path.ext (funext h2)]
    have hshell' : T.height ⁻¹' Ioo 0 1 = T'.shell := (hshell.trans hl.range_eq).symm
    have hjoin : ∀ y ∈ T.height ⁻¹' Ioo 0 1,
        ∃ y', T.height y' = 1 / 2 ∧ JoinedIn (T.height ⁻¹' Ioo 0 1) y y' := by
      intro y hy
      obtain ⟨b, hb⟩ : ∃ b, T.height b = 1 / 2 := ⟨_, hpath.nonempty.choose_spec⟩
      obtain ⟨⟨a, t⟩, rfl⟩ : y ∈ range e := hl.range_eq ▸ hy
      obtain ⟨g₁, -, hg₁⟩ := hek
      obtain ⟨⟨a₁, t₁⟩, he₁⟩ : b ∈ range e := hl.range_eq ▸
        (show T.height b ∈ Ioo (0 : ℝ) 1 by rw [hb]; norm_num)
      refine ⟨e (a, t₁), by rw [hg₁, ← hg₁ a₁, he₁, hb], ?_⟩
      exact ⟨{ toFun := fun u => e (a, (1 - (u : ℝ)) * t + u * t₁)
               continuous_toFun := heo.continuous.comp (by fun_prop)
               source' := by simp
               target' := by simp },
        fun u => hl.range_eq ▸ mem_range_self _⟩
    obtain ⟨γ₁, hγ₁⟩ := GraphThickening.surjective_map_shell T T' hs hs' hT' hjoin
      ⟨p x, hshell'.superset (p x).2⟩ (Path.Homotopic.Quotient.mk cl)
    induction γ₁ using Path.Homotopic.Quotient.ind with | mk γ₁ => ?_
    let γ₂ : Path (p x) (p x) :=
      { toFun := fun u => ⟨γ₁ u, hshell'.subset (γ₁ u).2⟩
        continuous_toFun := by fun_prop
        source' := Subtype.ext (show (γ₁ 0).1 = (p x).1 by rw [γ₁.source])
        target' := Subtype.ext (show (γ₁ 1).1 = (p x).1 by rw [γ₁.target]) }
    obtain ⟨a, ha⟩ := (hp x).2 (Path.Homotopic.Quotient.mk γ₂)
    induction a using Path.Homotopic.Quotient.ind with | mk a => ?_
    have ha' : (a.map p.continuous).Homotopic γ₂ := Path.Homotopic.Quotient.eq.1 ha
    have hcl : ((a.map p.continuous).map continuous_subtype_val).Homotopic cl :=
      (ha'.map ⟨Subtype.val, continuous_subtype_val⟩).trans
        (Path.Homotopic.Quotient.eq.1 hγ₁)
    have hh := ((hmark a).map
      ⟨fun y : T'.shell => h y, h.continuous.comp continuous_subtype_val⟩)
    rw [Path.map_trans, Path.map_trans] at hh
    refine ((hcl.symm.map ⟨h, h.continuous⟩).hcomp (Path.Homotopic.refl _)).trans ?_
    refine Path.Homotopic.trans ?_
      ((Path.Homotopic.refl _).hcomp (hcl.map ⟨Φ, Φ.continuous⟩))
    refine key (hΦp x).symm hh (fun u => ?_) fun u => ?_
    · simp only [Path.trans_apply]
      split_ifs <;> rfl
    · simp only [Path.trans_apply]
      split_ifs <;> first | rfl | exact (hΦp (a _)).symm

end Canon
