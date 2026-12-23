import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SurfaceClasses
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistAlexander
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistClasses

/-!
# The Alexander polynomial of the knot of a separating band

In an embedded surface with one boundary circle let a band have a height which is at most `0` on
the boundary.  The part above the middle gives a piece of the Heegaard surface bounded by the core;
a knot spanned by it has the polynomial of the Seifert matrix of the Lagrangian projection in a
frame adapted to the two sides of the band.

## Main results

* `FiniteTypeFoundations.BandTwist.upperPiece_spec`: the piece;
* `FiniteTypeFoundations.BandTwist.isNormalizedAlexanderPolynomial_knot_of_band`: the polynomial.
-/

open Set Topology Function Filter Matrix FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.BandTwist

open MoritaCore Regluing

variable {M : Type} [TopologicalSpace M] [T2Space M] {H₁ H₂ : Set M} {gH : ℕ}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {e : S → M}
  {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ}

/-- The part of the surface of the splitting above the middle of the band. -/
def upperPiece (he' : range e ⊆ H₁ ∩ H₂) (h : S → ℝ) : Set ↥(H₁ ∩ H₂) :=
  surfaceMap he' '' {x | 1 / 2 < h x}

omit [T2Space S] in
/-- The image of an open set inside the surface is open in the surface of the splitting. -/
theorem isOpen_image_of_subset_interior (hH : Manifold3.IsHeegaardSplitting gH H₁ H₂)
    (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂) {W : Set S} (hW : IsOpen W)
    (hWi : W ⊆ (𝓡∂ 2).interior S) : IsOpen (surfaceMap he' '' W) := by
  have hι : IsEmbedding (surfaceMap he') := (isClosedEmbedding_surfaceMap he' he).isEmbedding
  obtain ⟨O, hO, rfl⟩ := hι.isInducing.isOpen_iff.1 hW
  have e₀ : surfaceMap he' '' (surfaceMap he' ⁻¹' O) =
      O ∩ surfaceMap he' '' (𝓡∂ 2).interior S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x, hWi hx, rfl⟩
    · rintro ⟨hy, x, -, rfl⟩
      exact ⟨x, hy, rfl⟩
  rw [e₀]
  exact hO.inter (isOpen_image_interior he' hH he)

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points of positive height are inside. -/
theorem subset_interior_of_pos (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0) {a : ℝ} (ha : 0 ≤ a) :
    {x | a < h x} ⊆ (𝓡∂ 2).interior S := fun x hx => by
  by_contra hi
  have := hbd x ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).2 hi)
  simp only [mem_ofPred_eq] at hx
  linarith

omit [T2Space S] in
/-- **The piece above the middle.** -/
theorem upperPiece_spec [Nonempty ((𝓡∂ 2).boundary S)]
    (hH : Manifold3.IsHeegaardSplitting gH H₁ H₂) (he : IsEmbedding e)
    (he' : range e ⊆ H₁ ∩ H₂) (hb : IsHeight b h) (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0)
    (hpc : IsPathConnected {x | 1 / 2 < h x}) :
    IsOpen (upperPiece he' h) ∧ IsPathConnected (upperPiece he' h) ∧
      closure (upperPiece he' h) = surfaceMap he' '' {x | 1 / 2 ≤ h x} ∧
      closure (upperPiece he' h) ≠ univ ∧
      frontier (upperPiece he' h) = bandCore (surfaceMap he' ∘ b) := by
  have hcl := isClosedEmbedding_surfaceMap he' he
  have hopen : IsOpen (upperPiece he' h) := isOpen_image_of_subset_interior hH he he'
    (isOpen_lt continuous_const hb.continuous) (subset_interior_of_pos hbd (by norm_num))
  have hclS : closure {x | 1 / 2 < h x} = {x | 1 / 2 ≤ h x} := by
    refine Subset.antisymm (closure_minimal (fun x (hx : 1 / 2 < h x) => hx.le)
      (isClosed_le continuous_const hb.continuous)) fun x (hx : 1 / 2 ≤ h x) => ?_
    rcases hx.lt_or_eq with hlt | heq
    · exact subset_closure hlt
    obtain ⟨⟨z, s⟩, rfl⟩ := hb.mem_range x (by rw [← heq]; norm_num)
    rw [hb.apply_band] at heq
    have : NeBot (nhdsWithin (0 : ℝ) (Ioo 0 (1 / 2))) := left_nhdsWithin_Ioo_neBot (by norm_num)
    refine mem_closure_of_tendsto (f := fun ε : ℝ => b (z, projIcc 0 1 zero_le_one (1 / 2 + ε)))
      (b := nhdsWithin (0 : ℝ) (Ioo 0 (1 / 2))) ?_ ?_
    · refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      refine (hb.isEmbedding.continuous.comp (continuous_const.prodMk
        (continuous_projIcc.comp (continuous_const.add continuous_id)))).tendsto' 0 _ ?_
      show b (z, projIcc 0 1 zero_le_one (1 / 2 + 0)) = b (z, s)
      rw [add_zero, heq, projIcc_val]
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 1 / 2 < h (b _)
      rw [hb.apply_band, projIcc_of_mem _ ⟨by linarith [hε.1], by linarith [hε.2]⟩]
      show 1 / 2 < 1 / 2 + ε
      linarith [hε.1]
  have hclB : closure (upperPiece he' h) = surfaceMap he' '' {x | 1 / 2 ≤ h x} := by
    rw [upperPiece, hcl.closure_image_eq, hclS]
  refine ⟨hopen, hpc.image (hcl.continuous), hclB, ?_, ?_⟩
  · obtain ⟨⟨x₀, hx₀⟩⟩ := ‹Nonempty ((𝓡∂ 2).boundary S)›
    intro hu
    obtain ⟨x, hx, hxe⟩ := (hclB.symm.trans hu).symm.subset (mem_univ (surfaceMap he' x₀))
    obtain rfl := hcl.injective hxe
    simp only [mem_ofPred_eq] at hx
    linarith [hbd x hx₀]
  · rw [hopen.frontier_eq, hclB, upperPiece, ← image_sdiff hcl.injective, bandCore, image_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      simp only [mem_ofPred_eq, not_lt] at hx hx'
      obtain ⟨p, rfl⟩ := hb.mem_range x (by constructor <;> linarith)
      exact ⟨p, by rw [mem_ofPred_eq, ← hb.apply_band]; linarith, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      simp only [mem_ofPred_eq] at hp
      simp [hb.apply_band, hp]

omit [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A loop inside the embedded surface comes from the small surface. -/
theorem exists_lift_loop (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂) {y : ↥(H₁ ∩ H₂)}
    (p : Path y y) (hp : ∀ t, p t ∈ range (surfaceMap he')) :
    ∃ (x : S) (q : Path x x), ∀ t, surfaceMap he' (q t) = p t := by
  have hι : IsEmbedding (surfaceMap he') := (isClosedEmbedding_surfaceMap he' he).isEmbedding
  let r : Path (⟨y, by simpa using hp 0⟩ : range (surfaceMap he')) ⟨y, by simpa using hp 0⟩ :=
    p.subtypeMk hp
  refine ⟨_, r.map hι.toHomeomorph.symm.continuous, fun t => ?_⟩
  exact congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply (r t))

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [SimplyConnectedSpace M] {oM : Manifold.Orientation (𝓡 3) M} {n m : ℕ}

omit [T2Space S] in
/-- **The Alexander polynomial of the knot of a band.** -/
theorem isNormalizedAlexanderPolynomial_knot_of_band
    (hH : Manifold3.IsHeegaardSplitting (n + m) H₁ H₂) (hS : Surface.IsOfType S (n + m) 1 0)
    (he : IsEmbedding e) (he' : range e ⊆ H₁ ∩ H₂)
    (γ : C(Circle, S)) (hγi : Injective γ) (hγr : range γ = (𝓡∂ 2).boundary S)
    (E : FundamentalGroup S (γ 1) ≃* FreeGroup (Fin (n + m) ⊕ Fin (n + m)))
    (hE : E (FundamentalGroup.circleClass γ) = Surface.surfaceRelator (n + m))
    (hb : IsHeight b h) (hbd : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0)
    [PathConnectedSpace {y | h y ≤ 1 / 6}] [PathConnectedSpace {y | 1 / 6 ≤ h y}]
    (hx : h (γ 1) ≤ 1 / 6) (q₀ : {y | 1 / 6 ≤ h y}) (P : Path (q₀ : S) (γ 1))
    (hlow : ∀ (H : Type) [CommGroup H] (χ : FundamentalGroup S (γ 1) →* H),
      (∀ a, χ (E.symm (FreeGroup.map (lastIndex n m) a)) = 1) →
        ∀ y : FundamentalGroup {y | h y ≤ 1 / 6} ⟨γ 1, hx⟩,
          χ (map ⟨Subtype.val, continuous_subtype_val⟩ ⟨γ 1, hx⟩ y) = 1)
    (hup : ∀ a, ∃ y : FundamentalGroup {y | 1 / 6 ≤ h y} q₀,
      E.symm (FreeGroup.map (firstIndex n m) a) = fundamentalGroupMulEquivOfPath P
        (map ⟨Subtype.val, continuous_subtype_val⟩ _ y))
    (hup' : ∀ y : FundamentalGroup {y | 1 / 6 ≤ h y} q₀, ∃ a,
      fundamentalGroupMulEquivOfPath P (map ⟨Subtype.val, continuous_subtype_val⟩ _ y) =
        E.symm (FreeGroup.map (firstIndex n m) a))
    (L : Matrix (Fin (n + m) ⊕ Fin (n + m)) (Fin (n + m) ⊕ Fin (n + m)) ℤ)
    (hL : omegaMatrix (n + m) * L + Lᵀ * omegaMatrix (n + m) = omegaMatrix (n + m))
    (hLchar : ∀ (A : Type) [AddCommGroup A] (χ : Vec (n + m) →+ A),
      (∃ s₁ : FundamentalGroup ↥H₁ (pieceMap he (he'.trans inter_subset_left) (γ 1)) →*
          Multiplicative A, ∀ x,
        s₁ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_left)) (γ 1) (E.symm x)) =
          Multiplicative.ofAdd (χ (cl x - L *ᵥ cl x))) ∧
      ∃ s₂ : FundamentalGroup ↥H₂ (pieceMap he (he'.trans inter_subset_right) (γ 1)) →*
          Multiplicative A, ∀ x,
        s₂ (FundamentalGroup.map (pieceMap he (he'.trans inter_subset_right)) (γ 1) (E.symm x)) =
          Multiplicative.ofAdd (χ (L *ᵥ cl x)))
    {τ : ↥(H₁ ∩ H₂) → ↥(H₁ ∩ H₂)} {c : ↥(H₁ ∩ H₂) × ℝ → M} (D : TwistModel oM H₁ H₂ τ)
    (hc : IsBicollar H₁ H₂ c)
    (hspan : ∀ B : Set ↥(H₁ ∩ H₂), IsOpen B → IsPathConnected B → closure B ≠ univ →
      frontier B = bandCore (surfaceMap he' ∘ b) → D.IsSpanned c B) :
    Alexander.IsNormalizedAlexanderPolynomial ↥D.knot.complement
      (seifertDet (seifertCorner n m L)) := by
  have : PathConnectedSpace S := hS.pathConnectedSpace
  have : PathConnectedSpace ↥(H₁ ∩ H₂) := pathConnectedSpace_surface hH
  have : Nonempty ((𝓡∂ 2).boundary S) := ⟨⟨γ 1, hγr ▸ mem_range_self 1⟩⟩
  obtain ⟨T, hTx, hTlow, hTup, hTgen, hpc⟩ :=
    exists_classTransport_sides hb E hx q₀ P hlow hup hup'
  obtain ⟨Tc, hTc, hall⟩ := exists_surfaceClasses hH hS he he' γ hγi hγr E hE T hTx
  obtain ⟨hBo, hBc, hBcl, hBne, hBf⟩ := upperPiece_spec hH he he' hb hbd hpc
  have hsp := hspan _ hBo hBc hBne hBf
  have hlift : ∀ {y : ↥(H₁ ∩ H₂)} (p : Path y y) {x : S} (q : Path x x),
      (∀ t, surfaceMap he' (q t) = p t) → Tc.toFun p = T.toFun q := fun {y} p {x} q hq => by
    rw [← hTc x q]
    exact Tc.toFun_congr _ _ fun t => (hq t).symm
  have hhandlebody : ∀ {H : Set M}, (↥H ≃ₜ ↥(Manifold3.handlebody (n + m))) →
      PathConnectedSpace ↥H := fun {H} f => by
    have : PathConnectedSpace ↥(Manifold3.handlebody (n + m)) :=
      isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody _)
    exact f.symm.surjective.pathConnectedSpace f.symm.continuous
  have : PathConnectedSpace ↥H₁ := hhandlebody hH.exists_homeomorph_fst.choose
  have : PathConnectedSpace ↥H₂ := hhandlebody hH.exists_homeomorph_snd.choose
  have hTc' : ∀ p : Path (γ 1) (γ 1), (Tc.comap (surfaceInclusion he he')).toFun p =
      Multiplicative.ofAdd (cl (E (fromPath (Path.Homotopic.Quotient.mk p)))) := fun p =>
    (hTc _ p).trans (hTx p)
  refine isNormalizedAlexanderPolynomial_knot_of_classes hH hc hsp Tc hall L hL
    (fun A _ χ => ?_) (fun y p hp i => ?_) (fun y p hp i => ?_) fun i => ?_
  · obtain ⟨⟨s₁, h₁⟩, s₂, h₂⟩ := hLchar A χ
    refine ⟨exists_pieceTransport hH hS he he' γ hγi hγr E hE _ (inclFst H₁ H₂) rfl hTc' _ s₁
      fun x => (h₁ x).trans ?_,
      exists_pieceTransport hH hS he he' γ hγi hγr E hE _ (inclSnd H₁ H₂) rfl hTc' _ s₂
      fun x => (h₂ x).trans rfl⟩
    simp
  · -- off the piece
    let ev : Multiplicative (Vec (n + m)) →* Multiplicative ℤ :=
      AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ℤ) (firstIndex n m i))
    have hι : IsEmbedding (surfaceMap he') := (isClosedEmbedding_surfaceMap he' he).isEmbedding
    have hU : IsOpen (surfaceMap he' '' {x | 0 < h x}) := isOpen_image_of_subset_interior hH he he'
      (isOpen_lt continuous_const hb.continuous) (subset_interior_of_pos hbd le_rfl)
    have hUV : surfaceMap he' '' {x | 0 < h x} ∪ (closure (upperPiece he' h))ᶜ = univ := by
      rw [hBcl]
      exact eq_univ_of_forall fun y => (em (y ∈ surfaceMap he' '' {x | 1 / 2 ≤ h x})).imp
        (fun ⟨x, hx, e⟩ => ⟨x, by simp only [mem_ofPred_eq] at hx ⊢; linarith, e⟩) id
    let back : C(↥(surfaceMap he' '' {x | 0 < h x}), S) :=
      ⟨fun z => hι.toHomeomorph.symm ⟨z, image_subset_range _ _ z.2⟩,
        hι.toHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    have hback : ∀ z, surfaceMap he' (back z) = z := fun z =>
      congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨z, image_subset_range _ _ z.2⟩)
    let zero : PathTransport ↥((closure (upperPiece he' h))ᶜ) (Multiplicative ℤ) :=
      restrict (Tc.map (1 : Multiplicative (Vec (n + m)) →* Multiplicative ℤ)) _
    have hsmall : ∀ z : S, surfaceMap he' z ∉ closure (upperPiece he' h) → h z < 1 / 2 :=
      fun z hz => not_le.1 fun hle => hz (hBcl ▸ ⟨z, hle, rfl⟩)
    obtain ⟨σ, hσU, hσV⟩ := exists_glue hU isClosed_closure.isOpen_compl hUV
      ((T.map ev).comap back) zero fun z q => by
        refine (?_ : ev (T.toFun (q.map (back.continuous.comp (continuous_inclusion
          inter_subset_left)))) = 1)
        refine Multiplicative.toAdd.injective (hTlow _ _ (fun t => hsmall _ ?_) i)
        have := (q t).2.2
        rw [← hback (Set.inclusion inter_subset_left (q t))] at this
        exact this
    have hband : IsPathConnected ({x | 0 < h x} ∩ {x | h x < 1 / 2}) := by
      have e₀ : {x | 0 < h x} ∩ {x | h x < 1 / 2} =
          (fun p : Circle × ℝ => b (p.1, projIcc 0 1 zero_le_one p.2)) ''
            (univ ×ˢ Ioo (0 : ℝ) (1 / 2)) := by
        ext x
        constructor
        · rintro ⟨h0, h1⟩
          simp only [mem_ofPred_eq] at h0 h1
          obtain ⟨⟨z, s⟩, rfl⟩ := hb.mem_range x ⟨h0.le, by linarith⟩
          rw [hb.apply_band] at h0 h1
          exact ⟨(z, (s : ℝ)), ⟨mem_univ _, h0, h1⟩, by simp⟩
        · rintro ⟨⟨z, s⟩, ⟨-, hs0, hs1⟩, rfl⟩
          simp only [mem_inter_iff, mem_ofPred_eq, hb.apply_band]
          rw [projIcc_of_mem _ ⟨hs0.le, by linarith⟩]
          exact ⟨hs0, hs1⟩
      rw [e₀]
      exact ((isPathConnected_univ).prod
        ((convex_Ioo (0 : ℝ) (1 / 2)).isPathConnected ⟨1 / 4, by norm_num, by norm_num⟩)).image
        (hb.isEmbedding.continuous.comp
          (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)))
    have hST : SameLoops (σ.comap (surfaceInclusion he he'))
        ((Tc.map ev).comap (surfaceInclusion he he')) := by
      refine SameLoops.trans (τ' := T.map ev) ?_ fun x q => (congrArg ev (hTc x q)).symm
      refine sameLoops_of_cover (U := {x | 0 < h x}) (V := {x | h x < 1 / 2})
        (isOpen_lt continuous_const hb.continuous) (isOpen_lt hb.continuous continuous_const)
        (eq_univ_of_forall fun x => (lt_or_ge (h x) (1 / 2)).symm.imp
          (fun hx => show 0 < h x by linarith) id) hband (fun z q => ?_) fun z q => ?_
      · let r : Path (⟨surfaceMap he' z, mem_image_of_mem _ z.2⟩ :
            ↥(surfaceMap he' '' {x | 0 < h x})) ⟨surfaceMap he' z, mem_image_of_mem _ z.2⟩ :=
          q.map (show Continuous fun w : {x | 0 < h x} =>
              (⟨surfaceMap he' w, mem_image_of_mem _ w.2⟩ :
                ↥(surfaceMap he' '' {x | 0 < h x})) from
            (hι.continuous.comp continuous_subtype_val).subtype_mk _)
        refine Eq.trans (σ.toFun_congr _ _ fun _ => rfl) ((hσU _ r).trans ?_)
        exact congrArg ev (T.toFun_congr _ _ fun t => hι.injective (hback _))
      · have hout : ∀ w : {x | h x < 1 / 2},
            surfaceMap he' w ∈ (closure (upperPiece he' h))ᶜ := fun w => by
          rw [hBcl]
          rintro ⟨x, hx, hxe⟩
          obtain rfl := hι.injective hxe
          have hw : h w < 1 / 2 := w.2
          simp only [mem_ofPred_eq] at hx
          linarith
        let r : Path (⟨surfaceMap he' z, hout z⟩ : ↥((closure (upperPiece he' h))ᶜ))
            ⟨surfaceMap he' z, hout z⟩ :=
          q.map (show Continuous fun w : {x | h x < 1 / 2} =>
              (⟨surfaceMap he' w, hout w⟩ : ↥((closure (upperPiece he' h))ᶜ)) from
            (hι.continuous.comp continuous_subtype_val).subtype_mk _)
        refine Eq.trans (σ.toFun_congr _ _ fun _ => rfl) ((hσV _ r).trans ?_)
        refine Multiplicative.toAdd.injective (Eq.symm ?_)
        exact hTlow _ (q.map continuous_subtype_val) (fun t => (q t).2) i
    have key := sameLoops_of_surfaceMap hH hS he he' γ hγi hγr E hE hST y p
    refine (congrArg Multiplicative.toAdd key.symm).trans ?_
    refine congrArg Multiplicative.toAdd
      ((σ.toFun_congr _ _ fun _ => rfl).trans (hσV _ (p.subtypeMk hp)))
  · obtain ⟨x, q, hq⟩ := exists_lift_loop he he' p fun t => image_subset_range _ _ (hp t)
    rw [hlift p q hq]
    refine hTup _ q (fun t => ?_) i
    obtain ⟨z, hz, hzt⟩ := hp t
    rw [← hq t] at hzt
    obtain rfl := (isClosedEmbedding_surfaceMap he' he).injective hzt
    exact hz
  · obtain ⟨x, q, hq, hqT⟩ := hTgen i
    refine ⟨_, q.map (surfaceInclusion he he').continuous, fun t => ⟨q t, hq t, rfl⟩, ?_⟩
    rw [hlift (q.map (surfaceInclusion he he').continuous) q fun _ => rfl]
    exact hqT

end FiniteTypeFoundations.BandTwist
