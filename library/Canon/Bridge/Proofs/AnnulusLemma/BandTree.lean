/-
The tree of a band and a region with a loop parallel to a power of the core.
-/
import Canon.Bridge.Proofs.AnnulusLemma.DualSurface
import Canon.Bridge.Proofs.AnnulusLemma.Fine
import Canon.Bridge.Proofs.AnnulusLemma.Straddle
import Canon.Lemmas.Manifold3.Retract
import Canon.Lemmas.Manifold3.AnnulusLemma.Nesting

/-!
# The tree of a band

Let a band in the boundary of a bounded piece and a region `R` off it have no cut for the trivial
subgroup on the parts outside them, let only the elements of an abelian subgroup through the core
commensurate it, and let a loop in the interior of `R` be a non-zero power of the core. A fine
triangulation gives a line setting, its strip potential gives a tree on the parts in which the two
sides of the band are the ends of an edge fixed by powers of the core only, and some lift of the
neighbourhood of `R` meets parts on both sides of that edge.

## Main results

* `AnnulusLemma.exists_bandTree`
-/

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece manifoldBoundary)
open scoped Manifold

noncomputable section

namespace AnnulusLemma

/-- The class below a path to the translate of a point is the loop of the translation followed by
the class below a path to the point. -/
theorem pathClass_smul {M T : Type*} [TopologicalSpace M] [TopologicalSpace T] {p : T → M}
    (hp : Canon.IsUniversalCover p) (w₀ : T) (δ : Canon.deckTransformations p) (t : T) :
    (hp.pathClass w₀ (δ • t)).cast rfl (δ.2 t).symm =
      (hp.deckLoop w₀ δ)⁻¹.toPath.trans (hp.pathClass w₀ t) := by
  have := hp.simplyConnectedSpace
  have hc : Continuous fun e => δ • e := δ.1.continuous
  set Γ₀ := PathConnectedSpace.somePath w₀ (δ • w₀)
  set Γ := PathConnectedSpace.somePath w₀ t
  rw [Canon.IsUniversalCover.deckLoop, inv_inv, hp.pathClass_eq (Γ₀.trans (Γ.map hc)),
    hp.pathClass_eq Γ₀, hp.pathClass_eq Γ]
  show _ = ((qmk _).cast rfl _).trans (qmk _)
  rw [← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_trans]
  congr 1
  ext u
  simp only [Path.map_coe, Path.cast_coe, Function.comp_apply, Path.trans_apply]
  split_ifs
  · rfl
  · exact δ.2 _

/-- The loop of a translation, from any path below one that leads to the translate of the base
point. -/
theorem deckLoop_eq_inv {M T : Type*} [TopologicalSpace M] [TopologicalSpace T] {p : T → M}
    (hp : Canon.IsUniversalCover p) (w₀ : T) {δ : Canon.deckTransformations p}
    (Γ : Path w₀ (δ • w₀)) (γ : Path (p w₀) (p w₀)) (h : ∀ u, p (Γ u) = γ u) :
    hp.deckLoop w₀ δ = (FundamentalGroup.fromPath (qmk γ))⁻¹ := by
  rw [Canon.IsUniversalCover.deckLoop, hp.pathClass_eq Γ, ← Path.Homotopic.Quotient.mk_cast]
  congr 2
  exact congrArg qmk (Path.ext (funext h))

variable {X : Type} [TopologicalSpace X]

/-- **The tree of a band**, with a lift of the neighbourhood of the region whose parts are on
different sides of the edge of the band, to which a path in the neighbourhood carries the loop as
the same power of the core. -/
theorem exists_bandTree (hX : TorusTheorem.IsBoundedPiece X) (η : C(Circle × ℝ, X))
    (hη : IsEmbedding η) (hηB : range η ⊆ manifoldBoundary 3 X)
    (hηo : IsOpen (Subtype.val ⁻¹' range η : Set (manifoldBoundary 3 X)))
    (hηinj : Injective (FundamentalGroup.map η (1, 0)))
    {R R₀ Rp D : Set X} (hD : D = manifoldBoundary 3 X \ (R ∪ η '' {z | z.2 = 0}))
    (hRc : IsCompact R) (hRRp : R ⊆ Rp) (hRpB : Rp ⊆ manifoldBoundary 3 X)
    (hRpo : IsOpen (Subtype.val ⁻¹' Rp : Set (manifoldBoundary 3 X)))
    (hdisj : Disjoint (range η) Rp) (hR₀ : R₀ ⊆ R)
    (hR₀o : IsOpen (Subtype.val ⁻¹' R₀ : Set (manifoldBoundary 3 X)))
    (hmeet : ∀ y ∈ Rp, ∃ z ∈ D, JoinedIn Rp y z)
    (hcut : ∀ x₀ : X, ∀ S : Set (Piece x₀ D),
      TorusTheorem.IsCut (⊥ : Subgroup (FundamentalGroup X x₀)) S → S = ∅ ∨ S = univ)
    {A : Subgroup (FundamentalGroup X (η (1, 0)))} {b : FundamentalGroup X (η (1, 0))}
    (haA : coreClass η ∈ A) (hbA : b ∈ A) (hcomm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hgen : ∀ g ∈ A, ∃ i j : ℤ, g = coreClass η ^ i * b ^ j)
    (hb : (∀ (h : η (1, -1) ∈ D) (h' : η (1, 1) ∈ D),
      b • Piece.of h (qmk (bandArc η (-1))) = Piece.of h' (qmk (bandArc η 1))) ∨ b = 1)
    (hmal : ∀ (g : FundamentalGroup X (η (1, 0))) (i j : ℤ), i ≠ 0 →
      g * coreClass η ^ i * g⁻¹ = coreClass η ^ j → g ∈ A)
    {y : X} (l : Path y y) (hl : ∀ u, l u ∈ R₀) (β : Path (η (1, 0)) y) {m : ℤ} (hm : m ≠ 0)
    (hlβ : FundamentalGroup.fromPath (((qmk β).trans (qmk l)).trans (qmk β).symm) =
      coreClass η ^ m) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup X (η (1, 0))) V) (T : SimpleGraph V)
      (ν : Piece (η (1, 0)) D → V) (vl vr : V) (side : V → Prop),
      IsBandTree η T ν vl vr ∧
      (∀ u v, T.Adj u v → ¬ (u = vr ∧ v = vl) → ¬ (u = vl ∧ v = vr) → (side u ↔ side v)) ∧
      ∃ (x₁ x₂ : X) (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (γ : Path x₁ x₂)
        (q : Quotient (η (1, 0)) x₁), (∀ u, γ u ∈ Rp) ∧
        ¬ (side (ν (Piece.of hx₁ q)) ↔ side (ν (Piece.of hx₂ (q.trans (qmk γ))))) ∧
        ∃ θ : Path y x₁, (∀ u, θ u ∈ Rp) ∧ FundamentalGroup.fromPath
          (((q.trans (qmk θ).symm).trans (qmk l)).trans (q.trans (qmk θ).symm).symm) =
            coreClass η ^ m := by
  classical
  -- everything at a variable base point
  suffices key : ∀ (x₀ : X) (h : η (1, 0) = x₀) (a : FundamentalGroup X x₀),
      a = FundamentalGroup.fromPath ((coreClass η).toPath.cast h.symm h.symm) →
      ∀ (A : Subgroup (FundamentalGroup X x₀)) (b : FundamentalGroup X x₀) (β : Path x₀ y),
      a ∈ A → b ∈ A → (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
      (∀ g ∈ A, ∃ i j : ℤ, g = a ^ i * b ^ j) →
      ((∀ (h₁ : η (1, -1) ∈ D) (h₂ : η (1, 1) ∈ D),
        b • Piece.of h₁ (qmk ((bandArc η (-1)).cast h.symm rfl)) =
          Piece.of h₂ (qmk ((bandArc η 1).cast h.symm rfl))) ∨ b = 1) →
      (∀ (g : FundamentalGroup X x₀) (i j : ℤ), i ≠ 0 → g * a ^ i * g⁻¹ = a ^ j → g ∈ A) →
      FundamentalGroup.fromPath (((qmk β).trans (qmk l)).trans (qmk β).symm) = a ^ m →
      ∃ (V : Type) (_ : MulAction (FundamentalGroup X x₀) V) (T : SimpleGraph V)
        (ν : Piece x₀ D → V) (vl vr : V) (side : V → Prop),
        (T.IsTree ∧ (∀ (g : FundamentalGroup X x₀) ⦃x y⦄, T.Adj x y → T.Adj (g • x) (g • y)) ∧
          (∀ (g : FundamentalGroup X x₀) ⦃x y⦄, T.Adj x y → g • x = y → g • y ≠ x) ∧
          (∀ (g : FundamentalGroup X x₀) w, ν (g • w) = g • ν w) ∧ T.Adj vl vr ∧
          (∀ h₁ : η (1, -1) ∈ D, ν (Piece.of h₁ (qmk ((bandArc η (-1)).cast h.symm rfl))) = vl) ∧
          (∀ h₂ : η (1, 1) ∈ D, ν (Piece.of h₂ (qmk ((bandArc η 1).cast h.symm rfl))) = vr) ∧
          (∀ g ∈ Subgroup.zpowers a, g • vl = vl) ∧ (∀ g ∈ Subgroup.zpowers a, g • vr = vr) ∧
          ∀ g : FundamentalGroup X x₀, g • vl = vl → g • vr = vr → g ∈ Subgroup.zpowers a) ∧
        (∀ u v, T.Adj u v → ¬ (u = vr ∧ v = vl) → ¬ (u = vl ∧ v = vr) → (side u ↔ side v)) ∧
        ∃ (x₁ x₂ : X) (hx₁ : x₁ ∈ D) (hx₂ : x₂ ∈ D) (γ : Path x₁ x₂) (q : Quotient x₀ x₁),
          (∀ u, γ u ∈ Rp) ∧
          ¬ (side (ν (Piece.of hx₁ q)) ↔ side (ν (Piece.of hx₂ (q.trans (qmk γ))))) ∧
          ∃ θ : Path y x₁, (∀ u, θ u ∈ Rp) ∧ FundamentalGroup.fromPath
            (((q.trans (qmk θ).symm).trans (qmk l)).trans (q.trans (qmk θ).symm).symm) = a ^ m by
    obtain ⟨V, _, T, ν, vl, vr, side, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hside, hx⟩ :=
      key (η (1, 0)) rfl (coreClass η) (by simp) A b β haA hbA hcomm hgen
        (by simpa using hb) hmal hlβ
    exact ⟨V, inferInstance, T, ν, vl, vr, side, ⟨h1, h2, h3, h4, h5, by simpa using h6,
      by simpa using h7, h8, h9, h10⟩, hside, hx⟩
  intro x₀ h a ha A b β haA hbA hcomm hgen hb hmal hlβ
  have := hX.compactSpace
  have := hX.connectedSpace
  have hM := hX.isOrientableManifold.1
  have := hM.t2Space
  have := hM.locallyPathConnectedSpace
  -- a lifted piece fine at the core and at the loop
  have hmidB : middle η ⊆ manifoldBoundary 3 X := (middle_subset_range η).trans hηB
  have hmido : IsOpen (Subtype.val ⁻¹' middle η : Set (manifoldBoundary 3 X)) := by
    have he : IsOpenEmbedding fun z : Circle × ℝ =>
        (⟨η z, hηB (mem_range_self z)⟩ : manifoldBoundary 3 X) := by
      refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val hη, ?_⟩
      convert hηo using 1
      ext ⟨x, hx⟩
      simp [Subtype.ext_iff]
    convert he.isOpenMap {z | |z.2| < 1 / 2} (isOpen_lt (by fun_prop) continuous_const) using 1
    ext ⟨x, hx⟩
    simp [middle, Subtype.ext_iff]
  have hcore : IsCompact (η '' {z | z.2 = 0}) := by
    rw [show ({z | z.2 = 0} : Set (Circle × ℝ)) = univ ×ˢ {0} by ext z; simp]
    exact (isCompact_univ.prod isCompact_singleton).image η.continuous
  obtain ⟨_, _, T, _, p, κ, _, K, ρ, coord, hP, hfine⟩ := exists_isLiftedPiece_near hX
    hcore (isCompact_range l.continuous) hmidB ((hR₀.trans hRRp).trans hRpB) hmido hR₀o
    (image_mono fun z (hz : z.2 = 0) => show |z.2| < 1 / 2 by rw [hz]; norm_num)
    (range_subset_iff.2 hl)
    (hdisj.mono (middle_subset_range η) (hR₀.trans hRRp))
  have hp := hP.universal
  have := hp.simplyConnectedSpace
  have := TorusTheorem.locallyPathConnectedSpace_cover hP
  obtain ⟨w₀, rfl⟩ := hp.surjective x₀
  obtain ⟨L, hL0, hL⟩ := exists_bandLift hp η.continuous h.symm
  subst hL0
  obtain ⟨δ, hδ⟩ := exists_deck_bandLift hp hL
  -- the class of the translation
  have hδa : hp.deckLoop (L 0) δ = a⁻¹ := by
    let Γ : Path (L 0) (δ • L 0) :=
      ⟨⟨fun u => L (2 * Real.pi * u, 0), by fun_prop⟩, by simp [Prod.zero_eq_mk],
        by rw [hδ]; simp⟩
    let c : Path (η (1, 0)) (η (1, 0)) :=
      Canon.circlePath.map (η.comp ((ContinuousMap.id Circle).prodMk (.const Circle 0))).continuous
    rw [deckLoop_eq_inv hp (L 0) Γ (c.cast h.symm h.symm) fun u => hL _, ha]
    rfl
  have hzp : Subgroup.zpowers (hp.deckLoop (L 0) δ) = Subgroup.zpowers a := by
    rw [hδa, Subgroup.zpowers_inv]
  -- the lifts of the path to the loop and of the loop
  set Γ := hp.isCoveringMap.liftPath β (L 0) β.source
  have hΓ : ∀ u, p (Γ u) = β u := fun u => congrFun (hp.isCoveringMap.liftPath_lifts ..) u
  let Γβ : Path (L 0) (Γ 1) := ⟨Γ, hp.isCoveringMap.liftPath_zero .., rfl⟩
  have hy : p (Γ 1) = y := (hΓ 1).trans β.target
  set Λ := hp.isCoveringMap.liftPath l (Γ 1) (l.source.trans hy.symm)
  have hΛ : ∀ u, p (Λ u) = l u := fun u => congrFun (hp.isCoveringMap.liftPath_lifts ..) u
  let Γl : Path (Γ 1) (Λ 1) := ⟨Λ, hp.isCoveringMap.liftPath_zero .., rfl⟩
  have hend : Λ 1 = (δ ^ m) • Γ 1 := by
    have h1 : p ((δ ^ m) • Γ 1) = p (Λ 1) := by
      rw [show p ((δ ^ m) • Γ 1) = p (Γ 1) from (δ ^ m).2 _, hy, hΛ, l.target]
    refine hp.eq_of_pathClass_eq (L 0) h1.symm ?_
    have hβ : hp.pathClass (L 0) (Γ 1) = (qmk β).cast rfl hy := by
      rw [hp.pathClass_eq Γβ, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg qmk (Path.ext (funext hΓ))
    have hloop : (hp.deckLoop (L 0) (δ ^ m))⁻¹.toPath =
        ((qmk β).trans (qmk l)).trans (qmk β).symm := by
      have e : hp.deckLoop (L 0) (δ ^ m) = (a ^ m)⁻¹ := by
        rw [← inv_zpow, ← hδa]
        exact map_zpow (TorusTheorem.deckLoopEquiv hp (L 0)) δ m
      rw [e, inv_inv, ← hlβ]
    have hps := pathClass_smul hp (L 0) (δ ^ m) (Γ 1)
    rw [hloop, hβ, ← Canon.quotient_trans_cast_right,
      Path.Homotopic.Quotient.trans_assoc _ _ (qmk β), Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at hps
    have hl' : hp.pathClass (L 0) (Λ 1) =
        ((qmk β).trans (qmk l)).cast rfl ((hΛ 1).trans l.target) := by
      rw [hp.pathClass_eq (Γβ.trans Γl), ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_cast]
      refine congrArg qmk (Path.ext (funext fun u => ?_))
      simp only [Path.map_coe, Path.cast_coe, comp_apply, Path.trans_apply]
      split_ifs
      · exact hΓ _
      · exact hΛ _
    rw [hl']
    simpa using congrArg (fun q => q.cast rfl (((hΛ 1).trans l.target).trans hy.symm)) hps
  have hS : IsLineSetting p K ρ coord η L δ m R Rp D (Γl.cast rfl hend.symm) :=
    { piece := hP
      isEmbedding := hη
      band_subset := hηB
      isOpen_band := hηo
      injective_map := fun c => FundamentalGroup.map_injective_of_path η
        (PathConnectedSpace.somePath (1, 0) c) hηinj
      lift := hL
      deck := hδ
      ne_zero := hm
      isCompact_region := hRc
      region_subset := hRRp
      nbhd_subset := hRpB
      isOpen_nbhd := hRpo
      disjoint := hdisj
      eq_diff := hD
      path_mem := fun u => show p (Λ u) ∈ R from hR₀ ((hΛ u).symm ▸ hl u)
      fine_band := fun s c x hc hv hx hxB => (hfine (L (s, 0)) c hc hv x hx hxB).1
        (hL (s, 0) ▸ ⟨bandCover (s, 0), rfl, rfl⟩)
      fine_path := fun u c x hc hv hx hxB => hR₀ ((hfine _ c hc hv x hx hxB).2
        ⟨u, (hΛ u).symm⟩) }
  have hsideArc : ∀ (t : ℝ) (ht : η (1, t) ∈ D) (ht' : p (L (0, t)) ∈ D),
      Piece.of ht (qmk ((bandArc η t).cast h.symm rfl)) = hp.pieceAt (L 0) D (L (0, t)) ht' := by
    intro t ht ht'
    have he : p (L (0, t)) = η (1, t) := by rw [hL]; simp [bandCover]
    let Γt : Path (L 0) (L (0, t)) :=
      ⟨⟨fun u => L (0, (u : ℝ) * t), by fun_prop⟩, by simp [Prod.zero_eq_mk], by simp⟩
    rw [Canon.IsUniversalCover.pieceAt, hp.pathClass_eq Γt, ← Piece.of_cast he.symm ht ht',
      ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg (Piece.of ht) (congrArg qmk (Path.ext (funext fun u => ?_)))
    show η (1, (u : ℝ) * t) = p (L (0, (u : ℝ) * t))
    rw [hL]
    simp [bandCover]
  have hab : hS.coreElement = a⁻¹ := hδa
  have hbpart : b • hS.leftPart = hS.rightPart ∨ b = 1 := hb.imp (fun hb => by
    have hd : ∀ t : ℝ, t ≠ 0 → η (1, t) ∈ D := fun t ht => (hS.mem_region_iff _).2 ht
    exact (congrArg (b • ·) (hsideArc _ (hd (-1) (by norm_num)) _)).symm.trans
      ((hb _ (hd 1 one_ne_zero)).trans (hsideArc _ _ _))) id
  have hlift : ∀ x, p x ∈ Rp → ∃ x', p x' ∈ D ∧ JoinedIn (p ⁻¹' Rp) x x' := fun x hx => by
    obtain ⟨z, hz, γ, hγ⟩ := hmeet _ hx
    set G := hp.isCoveringMap.liftPath γ x γ.source
    have hG : ∀ u, p (G u) = γ u := fun u => congrFun (hp.isCoveringMap.liftPath_lifts ..) u
    exact ⟨G 1, by rw [hG, γ.target]; exact hz,
      ⟨⟨G, hp.isCoveringMap.liftPath_zero .., rfl⟩, fun u => show p (G u) ∈ Rp from
        (hG u).symm ▸ hγ u⟩⟩
  obtain ⟨φ, χ, hpot, x, x', hx, hx', ⟨G, hG⟩, -, ⟨ε, hε, ⟨Θ, hΘ⟩⟩, hne⟩ :=
    hS.exists_strip (A := A) (b := b)
    (hab ▸ A.inv_mem haA) hbA hcomm
    (fun g hg => by
      obtain ⟨i, j, rfl⟩ := hgen g hg
      exact ⟨-i, j, by rw [hab, inv_zpow, zpow_neg, inv_inv]⟩)
    hbpart
    (fun g i j hi e => hmal g (-i) (-j) (neg_ne_zero.2 hi) (by
      simpa [hab, inv_zpow, zpow_neg] using e))
    (hcut _) hlift
  obtain ⟨V, _, T', hT, hadj, hinv, ν, hν, hlr, -, hfix, side, hside, hother⟩ := hpot.exists_tree
  have hfix' : ∀ g ∈ Subgroup.zpowers a, g • ν hS.leftPart = ν hS.leftPart ∧
      g • ν hS.rightPart = ν hS.rightPart := by
    intro g hg
    rw [← hzp] at hg
    obtain ⟨i, rfl⟩ := hg
    exact ⟨by rw [← hν]; exact congrArg ν (hpot.zpow_smul_left i),
      by rw [← hν]; exact congrArg ν (hpot.zpow_smul_right i)⟩
  refine ⟨V, inferInstance, T', ν, ν hS.leftPart, ν hS.rightPart, side,
    ⟨hT, fun g x y => hadj g, fun g x y => hinv g, hν, hlr,
      fun h₁ => congrArg ν (hsideArc _ h₁ _), fun h₂ => congrArg ν (hsideArc _ h₂ _),
      fun g hg => (hfix' g hg).1, fun g hg => (hfix' g hg).2,
      fun g h₁ h₂ => hzp ▸ hfix g h₁ h₂⟩,
    hother, p x, p x', hx, hx', G.map hp.isCoveringMap.continuous, hp.pathClass (L 0) x,
    hG, fun e => hne ?_, (Θ.map hp.isCoveringMap.continuous).cast hy.symm (ε.2 x).symm,
    fun u => hΘ u, ?_⟩
  · have e' := ((hside _).symm.trans e).trans (hside _)
    rwa [show
      Piece.of hx' ((hp.pathClass (L 0) x).trans (qmk (G.map hp.isCoveringMap.continuous))) =
      hp.pieceAt (L 0) D x' hx' by rw [← hp.pathClass_eq G, hp.pathClass_trans]; rfl] at e'
  set g := (hp.deckLoop (L 0) ε)⁻¹
  set θ : Path y (p x) := (Θ.map hp.isCoveringMap.continuous).cast hy.symm (ε.2 x).symm
  have hq : (qmk β).trans (qmk θ) = g.toPath.trans (hp.pathClass (L 0) x) := by
    have hpc : (hp.pathClass (L 0) (ε • x)).cast rfl (ε.2 x).symm = (qmk β).trans (qmk θ) := by
      rw [hp.pathClass_eq (Γβ.trans Θ), ← Path.Homotopic.Quotient.mk_cast,
        ← Path.Homotopic.Quotient.mk_trans]
      refine congrArg qmk (Path.ext (funext fun u => ?_))
      simp only [θ, Path.map_coe, Path.cast_coe, comp_apply, Path.trans_apply]
      split_ifs
      · exact hΓ _
      · rfl
    rw [← hpc]
    exact pathClass_smul hp (L 0) ε x
  have hq' : (hp.pathClass (L 0) x).trans (qmk θ).symm = g⁻¹.toPath.trans (qmk β) := by
    have e : g.toPath.trans g⁻¹.toPath = Path.Homotopic.Quotient.refl _ := inv_mul_cancel g
    have e' : g⁻¹.toPath.trans g.toPath = Path.Homotopic.Quotient.refl _ := mul_inv_cancel g
    have := congrArg (fun z => (g⁻¹.toPath.trans z).trans (qmk θ).symm) hq
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at this
    rw [this, ← Path.Homotopic.Quotient.trans_assoc g⁻¹.toPath g.toPath, e',
      Path.Homotopic.Quotient.refl_trans]
  have hc : g * a ^ m * g⁻¹ = a ^ m := by
    rw [hcomm g (A.inv_mem hε) _ (A.zpow_mem haA m), mul_inv_cancel_right]
  refine Eq.trans ?_ hc
  rw [hq', ← hlβ]
  show _ = g⁻¹.toPath.trans ((((qmk β).trans (qmk l)).trans (qmk β).symm).trans g.toPath)
  have hrev : (g⁻¹.toPath.trans (qmk β)).symm = (qmk β).symm.trans g.toPath := by
    have e : g⁻¹.toPath.symm = g.toPath := inv_inv g
    rw [← e]
    induction g⁻¹.toPath using Path.Homotopic.Quotient.ind with | mk π =>
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_symm]
  rw [hrev]
  simp only [Path.Homotopic.Quotient.trans_assoc]

end AnnulusLemma

end
