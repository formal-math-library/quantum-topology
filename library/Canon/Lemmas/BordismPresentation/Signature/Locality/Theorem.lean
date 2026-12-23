/-
The signature of a piece gluing depends only on the boundary data and the signatures of the halves.
-/
import Canon.Lemmas.BordismPresentation.Signature.Locality.Restrict
import Canon.Lemmas.BordismPresentation.Signature.Wall.Thickening

/-!
# Locality of the signature of a piece gluing

Let `Z` be glued from `W` and `Y` along a piece of their boundaries and `Z'` from `W'` and `Y'`,
the boundaries matched by diffeomorphisms which respect the two gluings.  If the piece can be
pushed out of the way in the boundary of `W` and has an outward retraction in that of `Y`, then
on corresponding parts `s Z - s Z' = (s W - s W') + (s Y - s Y')`: the correction of Wall is the
same in the two gluings.

## Main results

* `BordismPresentation.SignatureLayer.isFourQuarters_of_isPieceGluing`.
* `BordismPresentation.SignatureLayer.signature_sub_eq_of_isPieceGluing`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module AlgebraicTopology BordismB TopologicalSpace
open BordismPresentation.Signature (HasOutwardRetraction)

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P} {P' : Type} [TopologicalSpace P'] [ChartedSpace H P']
  [IsManifold I ∞ P'] {o' : Manifold.Orientation I P'}
  {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {p : Manifold.Orientation I Q} {Q' : Type} [TopologicalSpace Q'] [ChartedSpace H Q']
  [IsManifold I ∞ Q'] {p' : Manifold.Orientation I Q'}
  {R : Type} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  {r : Manifold.Orientation I R} {R' : Type} [TopologicalSpace R'] [ChartedSpace H R']
  [IsManifold I ∞ R'] {r' : Manifold.Orientation I R'}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {W : Bounding I P o} {W' : Bounding I P' o'} {Y : Bounding I Q p} {Y' : Bounding I Q' p'}
  {Z : Bounding I R r} {Z' : Bounding I R' r'} {φ : P ≃ₘ^∞⟮I, I⟯ P'} {ψ : Q ≃ₘ^∞⟮I, I⟯ Q'}
  {χ : R ≃ₘ^∞⟮I, I⟯ R'} {ι₁ : F → P} {ι₂ : F → Q} {j₁ : W.carrier → Z.carrier}
  {j₂ : Y.carrier → Z.carrier} {j₁' : W'.carrier → Z'.carrier} {j₂' : Y'.carrier → Z'.carrier}

omit [FiniteDimensional ℝ E] [TopologicalSpace F] [ChartedSpace H P] [IsManifold I ∞ P]
  [ChartedSpace H P'] [IsManifold I ∞ P'] in
/-- A homeomorphism carries the frontier of the image of a piece to that of the image. -/
theorem image_subset_frontier_comp (φ : P ≃ₜ P') {ι : F → P} {A : Set F}
    (h : ι '' A ⊆ frontier (range ι)) : (φ ∘ ι) '' A ⊆ frontier (range (φ ∘ ι)) := by
  rw [range_comp, ← φ.image_frontier, image_comp]
  exact image_mono h

/-- Corresponding boundary points of two gluings stay so on the closure of the outside. -/
theorem exists_eq_of_mem_closure {A A' : Type} [TopologicalSpace A] [T2Space A]
    [TopologicalSpace A'] [T2Space A'] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {S T : Type} [TopologicalSpace T] [CompactSpace T] {ι : S → X} {f : X → A}
    {g : T → A} {f' : X → A'} {g' : T → A'} (hf : Continuous f) (hg : Continuous g)
    (hf' : Continuous f') (hg' : Continuous g')
    (h : ∀ x, x ∉ range ι → ∃ t, f x = g t ∧ f' x = g' t) {x : X}
    (hx : x ∈ closure (range ι)ᶜ) : ∃ t, f x = g t ∧ f' x = g' t := by
  let C : Set (X × T) := {z | f z.1 = g z.2 ∧ f' z.1 = g' z.2}
  have hC : IsClosed C :=
    (isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)).inter
      (isClosed_eq (hf'.comp continuous_fst) (hg'.comp continuous_snd))
  obtain ⟨⟨x', t⟩, ht, rfl⟩ := closure_minimal
    (fun y hy => by obtain ⟨t, ht⟩ := h y hy; exact ⟨(y, t), ht, rfl⟩)
    (hC.isCompact.image continuous_fst).isClosed hx
  exact ⟨t, ht⟩

variable {V : Type} [TopologicalSpace V] [T2Space V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) H) V] [IsManifold ((𝓡∂ 1).prod I) ∞ V]
  {oV : Manifold.Orientation ((𝓡∂ 1).prod I) V} {K : Z.carrier → V} {K' : Z'.carrier → V}

omit [T2Space V] in
/-- A half of a piece gluing keeps the orientations on its interior inside a seam union. -/
theorem isOrientedOnCore_comp {oW : Manifold.Orientation ((𝓡∂ 1).prod I) W.carrier}
    {oZ : Manifold.Orientation ((𝓡∂ 1).prod I) Z.carrier} {j : C(W.carrier, V)}
    {j₀ : W.carrier → Z.carrier} (hj : ∀ w, j w = K (j₀ w))
    (hd : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ j₀ w ∧
      oW.PreservesAt oZ j₀ w)
    (hK : ∀ w ∈ W.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ K (j₀ w) ∧
      oZ.PreservesAt oV K (j₀ w)) : IsOrientedOnCore W oW oV j := fun w hw => by
  rw [show (j : W.carrier → V) = K ∘ j₀ from funext hj]
  exact ⟨(hd w hw).1.comp _ _ (hK w hw).1, (hK w hw).2.comp (hd w hw).2
    ((hK w hw).1.mdifferentiableAt (by simp)) ((hd w hw).1.mdifferentiableAt (by simp))⟩

omit [T2Space V] in
/-- **Two piece gluings of the same boundary data fill the closed manifold of their results with
four quarters.** -/
theorem isFourQuarters_of_isPieceGluing (hι₁ : IsClosed (range ι₁)) (hι₂ : IsClosed (range ι₂))
    (hfr₁ : ι₁ '' J.boundary F ⊆ frontier (range ι₁))
    (hfr₂ : ι₂ '' J.boundary F ⊆ frontier (range ι₂)) (hφ : o.Preserves o' φ)
    (hψ : p.Preserves p' ψ)
    (h : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id ι₁) (Y.collar ∘ Prod.map id ι₂)
      W.orientation Y.orientation Z.orientation j₁ j₂)
    (h' : IsPieceGluing ((𝓡∂ 1).prod I) J (W'.collar ∘ Prod.map id (φ ∘ ι₁))
      (Y'.collar ∘ Prod.map id (ψ ∘ ι₂)) W'.orientation Y'.orientation Z'.orientation j₁' j₂')
    (hP : ∀ x, x ∉ range ι₁ → ∀ t,
      j₁ (W.collar (Manifold.halfLineMk 0, x)) = Z.collar (Manifold.halfLineMk 0, t) →
      j₁' (W'.collar (Manifold.halfLineMk 0, φ x)) = Z'.collar (Manifold.halfLineMk 0, χ t))
    (hQ : ∀ x, x ∉ range ι₂ → ∀ t,
      j₂ (Y.collar (Manifold.halfLineMk 0, x)) = Z.collar (Manifold.halfLineMk 0, t) →
      j₂' (Y'.collar (Manifold.halfLineMk 0, ψ x)) = Z'.collar (Manifold.halfLineMk 0, χ t))
    (hK : IsSeamGluing ((𝓡∂ 1).prod I) I Z.collar (Z'.collar ∘ Prod.map id χ) Z.orientation
      (-Z'.orientation) oV K K') :
    IsFourQuarters W W' Y Y' φ ψ (range ι₁) (range ι₂) oV
      ⟨K ∘ j₁, hK.1.1.comp h.1.1⟩ ⟨K' ∘ j₁', hK.1.2.comp h'.1.1⟩
      ⟨K ∘ j₂, hK.1.1.comp h.1.2⟩ ⟨K' ∘ j₂', hK.1.2.comp h'.1.2⟩ := by
  obtain ⟨⟨hKc, hKc'⟩, ⟨hKi, hKi'⟩, ⟨hKcov, hKag⟩, hKl, hKl', -⟩ := id hK
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, hag⟩, hl₁, hl₂, -⟩ := id h
  obtain ⟨⟨hc₁', hc₂'⟩, ⟨hi₁', hi₂'⟩, ⟨hcov', hag'⟩, hl₁', hl₂', -⟩ := id h'
  have := W.compactSpace_boundary
  have := Y.compactSpace_boundary
  have := Z.compactSpace_boundary
  have : T2Space P := (W.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (X := EuclideanHalfSpace 1) (Manifold.halfLineMk 0))).t2Space
  have : T2Space Q := (Y.isOpenEmbedding_collar.isEmbedding.comp
    (isEmbedding_prodMkRight (X := EuclideanHalfSpace 1) (Manifold.halfLineMk 0))).t2Space
  have hbc : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
      {oX : Manifold.Orientation I X} (B : Bounding I X oX),
      Continuous fun x : X => B.collar (Manifold.halfLineMk 0, x) := fun B =>
    B.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk continuous_id)
  have hinj : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
      {oX : Manifold.Orientation I X} (B : Bounding I X oX) {x y : X},
      B.collar (Manifold.halfLineMk 0, x) = B.collar (Manifold.halfLineMk 0, y) → x = y :=
    fun B x y e => (Prod.ext_iff.1 (B.injective_collar e)).2
  have hfr₁' := image_subset_frontier_comp φ.toHomeomorph hfr₁
  have hfr₂' := image_subset_frontier_comp ψ.toHomeomorph hfr₂
  -- boundary points of the results
  have hbd : ∀ {z : Z.carrier}, z ∈ ((𝓡∂ 1).prod I).boundary Z.carrier →
      ∃ t, z = Z.collar (Manifold.halfLineMk 0, t) := fun {z} hz => by
    rw [Z.boundary_eq] at hz
    obtain ⟨⟨s, t⟩, hs, rfl⟩ := hz
    exact ⟨t, by rw [show s = Manifold.halfLineMk 0 from
      (Manifold.halfLineMk_coord s).symm.trans (congrArg _ hs)]⟩
  have hbdZ : ∀ t, Z.collar (Manifold.halfLineMk 0, t) ∈
      ((𝓡∂ 1).prod I).boundary Z.carrier := fun t =>
    (Z.collar_mem_boundary_iff _ _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  have hL : ∀ x ∈ closure (range ι₁)ᶜ, ∃ t,
      j₁ (W.collar (Manifold.halfLineMk 0, x)) = Z.collar (Manifold.halfLineMk 0, t) ∧
      j₁' (W'.collar (Manifold.halfLineMk 0, φ x)) = Z'.collar (Manifold.halfLineMk 0, χ t) :=
    fun x hx => exists_eq_of_mem_closure (f := fun x => j₁ (W.collar (Manifold.halfLineMk 0, x)))
      (g := fun t => Z.collar (Manifold.halfLineMk 0, t))
      (f' := fun x => j₁' (W'.collar (Manifold.halfLineMk 0, φ x)))
      (g' := fun t => Z'.collar (Manifold.halfLineMk 0, χ t)) (hc₁.comp (hbc W)) (hbc Z)
      (hc₁'.comp ((hbc W').comp φ.continuous)) ((hbc Z').comp χ.continuous)
      (fun x hx => by
        obtain ⟨t, ht⟩ := hbd ((h.mem_boundary_left_iff hfr₁ _).2
          ⟨(_, x), ⟨rfl, subset_closure hx⟩, rfl⟩)
        exact ⟨t, ht, hP x hx t ht⟩) hx
  have hR : ∀ x ∈ closure (range ι₂)ᶜ, ∃ t,
      j₂ (Y.collar (Manifold.halfLineMk 0, x)) = Z.collar (Manifold.halfLineMk 0, t) ∧
      j₂' (Y'.collar (Manifold.halfLineMk 0, ψ x)) = Z'.collar (Manifold.halfLineMk 0, χ t) :=
    fun x hx => exists_eq_of_mem_closure (f := fun x => j₂ (Y.collar (Manifold.halfLineMk 0, x)))
      (g := fun t => Z.collar (Manifold.halfLineMk 0, t))
      (f' := fun x => j₂' (Y'.collar (Manifold.halfLineMk 0, ψ x)))
      (g' := fun t => Z'.collar (Manifold.halfLineMk 0, χ t)) (hc₂.comp (hbc Y)) (hbc Z)
      (hc₂'.comp ((hbc Y').comp ψ.continuous)) ((hbc Z').comp χ.continuous)
      (fun x hx => by
        obtain ⟨t, ht⟩ := hbd ((h.mem_boundary_right_iff hfr₂ _).2
          ⟨(_, x), ⟨rfl, subset_closure hx⟩, rfl⟩)
        exact ⟨t, ht, hQ x hx t ht⟩) hx
  -- where a half meets the reversed gluing
  have hmeet : ∀ w z', K (j₁ w) = K' z' → ∃ x ∈ closure (range ι₁)ᶜ,
      w = W.collar (Manifold.halfLineMk 0, x) ∧
        z' = j₁' (W'.collar (Manifold.halfLineMk 0, φ x)) := by
    intro w z' e
    obtain ⟨t, ht, rfl⟩ := (hKag _ _).1 e
    obtain ⟨⟨s, x⟩, ⟨rfl, hx⟩, rfl⟩ := (h.mem_boundary_left_iff hfr₁ _).1 (ht ▸ hbdZ t)
    obtain ⟨t', ht', ht''⟩ := hL x hx
    obtain rfl : t = t' := hinj Z (ht.symm.trans ht')
    exact ⟨x, hx, rfl, ht''.symm⟩
  have hmeet₂ : ∀ y z', K (j₂ y) = K' z' → ∃ x ∈ closure (range ι₂)ᶜ,
      y = Y.collar (Manifold.halfLineMk 0, x) ∧
        z' = j₂' (Y'.collar (Manifold.halfLineMk 0, ψ x)) := by
    intro y z' e
    obtain ⟨t, ht, rfl⟩ := (hKag _ _).1 e
    obtain ⟨⟨s, x⟩, ⟨rfl, hx⟩, rfl⟩ := (h.mem_boundary_right_iff hfr₂ _).1 (ht ▸ hbdZ t)
    obtain ⟨t', ht', ht''⟩ := hR x hx
    obtain rfl : t = t' := hinj Z (ht.symm.trans ht')
    exact ⟨x, hx, rfl, ht''.symm⟩
  have hseam : ∀ t, K (Z.collar (Manifold.halfLineMk 0, t)) =
      K' (Z'.collar (Manifold.halfLineMk 0, χ t)) := fun t => (hKag _ _).2 ⟨t, rfl, rfl⟩
  -- the interiors of the halves lie in the interiors of the results
  have hcore₁ : ∀ w ∈ W.core, w ∉ (W.collar ∘ Prod.map id ι₁) '' {p | p.1.1 0 = 0} ∧
      j₁ w ∈ Z.core := fun w hw => ⟨fun ⟨z, hz, e⟩ => hw (W.boundary_eq.ge ⟨_, hz, e⟩),
    fun hb => by
      obtain ⟨⟨s, x⟩, ⟨rfl, -⟩, rfl⟩ := (h.mem_boundary_left_iff hfr₁ _).1 hb
      exact hw ((W.collar_mem_boundary_iff _ _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))⟩
  have hcore₂ : ∀ w ∈ Y.core, w ∉ (Y.collar ∘ Prod.map id ι₂) '' {p | p.1.1 0 = 0} ∧
      j₂ w ∈ Z.core := fun w hw => ⟨fun ⟨z, hz, e⟩ => hw (Y.boundary_eq.ge ⟨_, hz, e⟩),
    fun hb => by
      obtain ⟨⟨s, x⟩, ⟨rfl, -⟩, rfl⟩ := (h.mem_boundary_right_iff hfr₂ _).1 hb
      exact hw ((Y.collar_mem_boundary_iff _ _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))⟩
  have hcore₁' : ∀ w ∈ W'.core, w ∉ (W'.collar ∘ Prod.map id (φ ∘ ι₁)) '' {p | p.1.1 0 = 0} ∧
      j₁' w ∈ Z'.core := fun w hw => ⟨fun ⟨z, hz, e⟩ => hw (W'.boundary_eq.ge ⟨_, hz, e⟩),
    fun hb => by
      obtain ⟨⟨s, x⟩, ⟨rfl, -⟩, rfl⟩ := (h'.mem_boundary_left_iff hfr₁' _).1 hb
      exact hw ((W'.collar_mem_boundary_iff _ _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))⟩
  have hcore₂' : ∀ w ∈ Y'.core, w ∉ (Y'.collar ∘ Prod.map id (ψ ∘ ι₂)) '' {p | p.1.1 0 = 0} ∧
      j₂' w ∈ Z'.core := fun w hw => ⟨fun ⟨z, hz, e⟩ => hw (Y'.boundary_eq.ge ⟨_, hz, e⟩),
    fun hb => by
      obtain ⟨⟨s, x⟩, ⟨rfl, -⟩, rfl⟩ := (h'.mem_boundary_right_iff hfr₂' _).1 hb
      exact hw ((Y'.collar_mem_boundary_iff _ _).2 (Manifold.halfLineCoord_mk_of_nonneg le_rfl))⟩
  have hKd : ∀ z ∈ Z.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ K z ∧
      Z.orientation.PreservesAt oV K z := fun z hz =>
    hKl z (notMem_collar_image_of_mem_core Z hz)
  have hKd' : ∀ z ∈ Z'.core, IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞ K' z ∧
      (-Z'.orientation).PreservesAt oV K' z := fun z hz => hKl' z fun ⟨q, hq, e⟩ => hz (by
    rw [← e]
    exact Z'.boundary_eq.ge ⟨(q.1, χ q.2), hq, rfl⟩)
  refine
    { isClosed_left := hι₁
      isClosed_right := hι₂
      preserves_left := hφ
      preserves_right := hψ
      injective := ⟨⟨hKi.comp hi₁, hKi'.comp hi₁'⟩, hKi.comp hi₂, hKi'.comp hi₂'⟩
      cover := fun v => ?_
      outer_left := fun w w' e => ?_
      outer_left_eq := fun x hx => ?_
      outer_right := fun y y' e => ?_
      outer_right_eq := fun x hx => ?_
      inner := fun w y e => ?_
      inner_right := fun w y e => ?_
      inner_left := fun w y e => ?_
      inner' := fun w y e => ?_
      piece_left := ?_
      piece_right := ?_
      oriented := ⟨⟨?_, ?_⟩, ?_, ?_⟩ }
  · rcases hKcov.ge (mem_univ v) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rcases hcov.ge (mem_univ z) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl (Or.inl ⟨w, rfl⟩)
      · exact Or.inr (Or.inl ⟨w, rfl⟩)
    · rcases hcov'.ge (mem_univ z) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl (Or.inr ⟨w, rfl⟩)
      · exact Or.inr (Or.inr ⟨w, rfl⟩)
  · obtain ⟨x, hx, e₁, e₂⟩ := hmeet w _ e
    exact ⟨x, hx, e₁, hi₁' e₂⟩
  · obtain ⟨t, e₁, e₂⟩ := hL x hx
    show K (j₁ _) = K' (j₁' _)
    rw [e₁, e₂, hseam]
  · obtain ⟨x, -, e₁, e₂⟩ := hmeet₂ y _ e
    exact ⟨x, e₁, hi₂' e₂⟩
  · obtain ⟨t, e₁, e₂⟩ := hR x hx
    show K (j₂ _) = K' (j₂' _)
    rw [e₁, e₂, hseam]
  · obtain ⟨f, e₁, e₂⟩ := (hag w y).1 (hKi e)
    exact ⟨_, mem_range_self f, _, mem_range_self f, e₁, e₂⟩
  · obtain ⟨x, -, e₁, e₂⟩ := hmeet w _ e
    obtain ⟨f, f₁, f₂⟩ := (hag' _ y).1 e₂.symm
    obtain rfl : x = ι₁ f := φ.injective (hinj W' f₁)
    exact ⟨_, mem_range_self f, _, mem_range_self f, e₁, f₂⟩
  · obtain ⟨x, -, e₁, e₂⟩ := hmeet₂ y _ e.symm
    obtain ⟨f, f₁, f₂⟩ := (hag' w _).1 e₂
    obtain rfl : x = ι₂ f := ψ.injective (hinj Y' f₂)
    exact ⟨_, mem_range_self f, _, mem_range_self f, f₁, e₁⟩
  · obtain ⟨f, e₁, e₂⟩ := (hag' w y).1 (hKi' e)
    exact ⟨_, mem_range_self f, _, mem_range_self f, e₁, e₂⟩
  · rintro _ ⟨f, rfl⟩
    exact ⟨⟨_, congrArg K ((hag _ _).2 ⟨f, rfl, rfl⟩).symm⟩,
      ⟨_, congrArg K' ((hag' _ _).2 ⟨f, rfl, rfl⟩).symm⟩⟩
  · rintro _ ⟨f, rfl⟩
    exact ⟨⟨_, congrArg K ((hag _ _).2 ⟨f, rfl, rfl⟩)⟩,
      ⟨_, congrArg K' ((hag' _ _).2 ⟨f, rfl, rfl⟩)⟩⟩
  · exact isOrientedOnCore_comp (K := K) (j₀ := j₁) (fun _ => rfl)
      (fun w hw => hl₁ w (hcore₁ w hw).1)
      fun w hw => hKd _ (hcore₁ w hw).2
  · exact isOrientedOnCore_comp (K := K') (fun _ => rfl)
      (fun w hw => ⟨(hl₁' w (hcore₁' w hw).1).1,
        Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl₁' w (hcore₁' w hw).1).2⟩)
      fun w hw => hKd' _ (hcore₁' w hw).2
  · exact isOrientedOnCore_comp (K := K) (j₀ := j₂) (fun _ => rfl)
      (fun w hw => hl₂ w (hcore₂ w hw).1)
      fun w hw => hKd _ (hcore₂ w hw).2
  · exact isOrientedOnCore_comp (K := K') (fun _ => rfl)
      (fun w hw => ⟨(hl₂' w (hcore₂' w hw).1).1,
        Manifold.Orientation.preservesAt_neg_neg_iff.2 (hl₂' w (hcore₂' w hw).1).2⟩)
      fun w hw => hKd' _ (hcore₂' w hw).2

/-- **Locality of the signature of a piece gluing.** -/
theorem signature_sub_eq_of_isPieceGluing (hE : finrank ℝ E = 3) (hι₁ : IsClosed (range ι₁))
    (hι₂ : IsClosed (range ι₂)) (hfr₁ : ι₁ '' J.boundary F ⊆ frontier (range ι₁))
    (hfr₂ : ι₂ '' J.boundary F ⊆ frontier (range ι₂)) (hφ : o.Preserves o' φ)
    (hψ : p.Preserves p' ψ) (hχ : r.Preserves r' χ)
    (h : IsPieceGluing ((𝓡∂ 1).prod I) J (W.collar ∘ Prod.map id ι₁) (Y.collar ∘ Prod.map id ι₂)
      W.orientation Y.orientation Z.orientation j₁ j₂)
    (h' : IsPieceGluing ((𝓡∂ 1).prod I) J (W'.collar ∘ Prod.map id (φ ∘ ι₁))
      (Y'.collar ∘ Prod.map id (ψ ∘ ι₂)) W'.orientation Y'.orientation Z'.orientation j₁' j₂')
    (hP : ∀ x, x ∉ range ι₁ → ∀ t,
      j₁ (W.collar (Manifold.halfLineMk 0, x)) = Z.collar (Manifold.halfLineMk 0, t) →
      j₁' (W'.collar (Manifold.halfLineMk 0, φ x)) = Z'.collar (Manifold.halfLineMk 0, χ t))
    (hQ : ∀ x, x ∉ range ι₂ → ∀ t,
      j₂ (Y.collar (Manifold.halfLineMk 0, x)) = Z.collar (Manifold.halfLineMk 0, t) →
      j₂' (Y'.collar (Manifold.halfLineMk 0, ψ x)) = Z'.collar (Manifold.halfLineMk 0, χ t))
    (Φ : C(unitInterval × P, P)) (hΦ0 : ∀ x, Φ (0, x) = x)
    (hΦ : ∀ τ, ∀ x ∈ closure (range ι₁)ᶜ, Φ (τ, x) ∈ closure (range ι₁)ᶜ)
    (hΦ1 : ∀ x ∈ closure (range ι₁)ᶜ, Φ (1, x) ∉ range ι₁)
    (hT : HasOutwardRetraction (range ι₂))
    {U : Opens Z.carrier} (hU : IsClosed (U : Set Z.carrier))
    {U' : Opens Z'.carrier} (hU' : IsClosed (U' : Set Z'.carrier))
    (hUU' : ∀ t, t ∈ Z.boundaryPart U ↔ χ t ∈ Z'.boundaryPart U')
    (hUF : ∀ f, j₁ (W.collar (Manifold.halfLineMk 0, ι₁ f)) ∈ U ↔
      j₁' (W'.collar (Manifold.halfLineMk 0, φ (ι₁ f))) ∈ U')
    {U₁ : Opens W.carrier} (hU₁ : ∀ w, w ∈ U₁ ↔ j₁ w ∈ U)
    {U₁' : Opens W'.carrier} (hU₁' : ∀ w, w ∈ U₁' ↔ j₁' w ∈ U')
    {U₂ : Opens Y.carrier} (hU₂ : ∀ w, w ∈ U₂ ↔ j₂ w ∈ U)
    {U₂' : Opens Y'.carrier} (hU₂' : ∀ w, w ∈ U₂' ↔ j₂' w ∈ U') {s s' sW sW' sY sY' : ℤ}
    (hs : Manifold.IsSignature 1 (Z.orientation.restrictOpens U) s)
    (hs' : Manifold.IsSignature 1 (Z'.orientation.restrictOpens U') s')
    (hsW : Manifold.IsSignature 1 (W.orientation.restrictOpens U₁) sW)
    (hsW' : Manifold.IsSignature 1 (W'.orientation.restrictOpens U₁') sW')
    (hsY : Manifold.IsSignature 1 (Y.orientation.restrictOpens U₂) sY)
    (hsY' : Manifold.IsSignature 1 (Y'.orientation.restrictOpens U₂') sY') :
    s - s' = (sW - sW') + (sY - sY') := by
  have : BoundarylessManifold I R := ⟨Z.isInteriorPoint_boundary⟩
  obtain ⟨V, _, _, _, _, _, hVb, oV, K, K', hK⟩ := Bounding.exists_isSeamGluing Z Z' χ hχ
  have hV : ∀ v : V, ((𝓡∂ 1).prod I).IsInteriorPoint v := fun v =>
    BoundarylessManifold.isInteriorPoint
  have hq := isFourQuarters_of_isPieceGluing hι₁ hι₂ hfr₁ hfr₂ hφ hψ h h' hP hQ hK
  obtain ⟨⟨hKc, hKc'⟩, ⟨hKi, hKi'⟩, ⟨hKcov, hKag⟩, hKl, hKl', -⟩ := id hK
  -- the part of `V` over the two parts
  have hne : ∀ z z', K z = K' z' → (z ∈ U ↔ z' ∈ U') := by
    intro z z' e
    obtain ⟨t, rfl, rfl⟩ := (hKag z z').1 e
    exact hUU' t
  have hmem : ∀ z, K z ∈ K '' U ∪ K' '' U' ↔ z ∈ U := fun z => by
    refine ⟨?_, fun hz => Or.inl ⟨z, hz, rfl⟩⟩
    rintro (⟨z₀, hz₀, e⟩ | ⟨z₀, hz₀, e⟩)
    · exact hKi e ▸ hz₀
    · exact (hne z z₀ e.symm).2 hz₀
  have hmem' : ∀ z, K' z ∈ K '' U ∪ K' '' U' ↔ z ∈ U' := fun z => by
    refine ⟨?_, fun hz => Or.inr ⟨z, hz, rfl⟩⟩
    rintro (⟨z₀, hz₀, e⟩ | ⟨z₀, hz₀, e⟩)
    · exact (hne z₀ z e).1 hz₀
    · exact hKi' e ▸ hz₀
  have hDo : IsOpen (K '' U ∪ K' '' U') := by
    rw [← isClosed_compl_iff, show (K '' U ∪ K' '' U')ᶜ = K '' (U : Set Z.carrier)ᶜ ∪
      K' '' (U' : Set Z'.carrier)ᶜ from ext fun v => ?_]
    · exact ((U.2.isClosed_compl.isCompact.image hKc).union
        (U'.2.isClosed_compl.isCompact.image hKc')).isClosed
    rcases hKcov.ge (mem_univ v) with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · rw [mem_compl_iff, hmem]
      refine ⟨fun hz => Or.inl ⟨z, hz, rfl⟩, ?_⟩
      rintro (⟨z₀, hz₀, e⟩ | ⟨z₀, hz₀, e⟩)
      · exact hKi e ▸ hz₀
      · exact fun hz => hz₀ ((hne z z₀ e.symm).1 hz)
    · rw [mem_compl_iff, hmem']
      refine ⟨fun hz => Or.inr ⟨z, hz, rfl⟩, ?_⟩
      rintro (⟨z₀, hz₀, e⟩ | ⟨z₀, hz₀, e⟩)
      · exact fun hz => hz₀ ((hne z₀ z e).2 hz)
      · exact hKi' e ▸ hz₀
  let D : Opens V := ⟨_, hDo⟩
  have hDc : IsClosed (D : Set V) :=
    ((hU.isCompact.image hKc).union (hU'.isCompact.image hKc')).isClosed
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc.isCompact
  have hDi : ∀ v : D, ((𝓡∂ 1).prod I).IsInteriorPoint v := fun v =>
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hV _)
  have hO : IsOrientation fun (z : singularChain D 4) x =>
      Manifold.IsLocalCycleAt (oV.restrictOpens D) z x :=
    Manifold.isOrientation_isLocalCycleAt _ (Bounding.finrank_model hE) (by norm_num) hDi
  have hcl : ∀ {A C : Type} [TopologicalSpace A] [TopologicalSpace C] {j : C → A}
      (_ : Continuous j) {U : Opens A} (_ : IsClosed (U : Set A)) {U₀ : Opens C}
      (_ : ∀ w, w ∈ U₀ ↔ j w ∈ U), IsClosed (U₀ : Set C) := by
    intro A C _ _ j hj U hU U₀ hU₀
    rw [show (U₀ : Set C) = j ⁻¹' U from ext hU₀]
    exact hU.preimage hj
  have hparts : ∀ {X X' : Type} {ι : F → X} (A : X → Z.carrier) (A' : X' → Z'.carrier)
      (φ : X → X') (_ : ∀ x, x ∉ range ι → ∃ t,
        A x = Z.collar (Manifold.halfLineMk 0, t) ∧
          A' (φ x) = Z'.collar (Manifold.halfLineMk 0, χ t))
      (_ : ∀ f, A (ι f) ∈ U ↔ A' (φ (ι f)) ∈ U') (x : X), A x ∈ U ↔ A' (φ x) ∈ U' := by
    intro X X' ι A A' φ hout hin x
    by_cases hx : x ∈ range ι
    · obtain ⟨f, rfl⟩ := hx
      exact hin f
    · obtain ⟨t, e₁, e₂⟩ := hout x hx
      rw [e₁, e₂]
      exact hUU' t
  have houtP : ∀ x, x ∉ range ι₁ → ∃ t,
      j₁ (W.collar (Manifold.halfLineMk 0, x)) = Z.collar (Manifold.halfLineMk 0, t) ∧
      j₁' (W'.collar (Manifold.halfLineMk 0, φ x)) = Z'.collar (Manifold.halfLineMk 0, χ t) :=
    fun x hx => by
      obtain ⟨t, e₁, e₂⟩ := (hKag _ _).1 (hq.outer_left_eq x (subset_closure hx))
      exact ⟨t, e₁, e₂⟩
  have houtQ : ∀ x, x ∉ range ι₂ → ∃ t,
      j₂ (Y.collar (Manifold.halfLineMk 0, x)) = Z.collar (Manifold.halfLineMk 0, t) ∧
      j₂' (Y'.collar (Manifold.halfLineMk 0, ψ x)) = Z'.collar (Manifold.halfLineMk 0, χ t) :=
    fun x hx => by
      obtain ⟨t, e₁, e₂⟩ := (hKag _ _).1 (hq.outer_right_eq x (subset_closure hx))
      exact ⟨t, e₁, e₂⟩
  have hP₁ : ∀ x, x ∈ W.boundaryPart U₁ ↔ φ x ∈ W'.boundaryPart U₁' := fun x =>
    (hU₁ _).trans ((hparts (fun x => j₁ (W.collar (Manifold.halfLineMk 0, x)))
      (fun x => j₁' (W'.collar (Manifold.halfLineMk 0, x))) φ houtP hUF x).trans (hU₁' _).symm)
  have hP₂ : ∀ x, x ∈ Y.boundaryPart U₂ ↔ ψ x ∈ Y'.boundaryPart U₂' := fun x =>
    (hU₂ _).trans ((hparts (fun x => j₂ (Y.collar (Manifold.halfLineMk 0, x)))
      (fun x => j₂' (Y'.collar (Manifold.halfLineMk 0, x))) ψ houtQ (fun f => by
        have e : j₁ (W.collar (Manifold.halfLineMk 0, ι₁ f)) =
            j₂ (Y.collar (Manifold.halfLineMk 0, ι₂ f)) := (h.2.2.1.2 _ _).2 ⟨f, rfl, rfl⟩
        have e' : j₁' (W'.collar (Manifold.halfLineMk 0, φ (ι₁ f))) =
            j₂' (Y'.collar (Manifold.halfLineMk 0, ψ (ι₂ f))) := (h'.2.2.1.2 _ _).2 ⟨f, rfl, rfl⟩
        rw [← e, ← e']
        exact hUF f) x).trans (hU₂' _).symm)
  have hsum := hq.signatureIn_part_eq hE D hO hV
    (hcl h.1.1 hU hU₁) (fun w => (hU₁ w).trans (hmem _).symm)
    (hcl h'.1.1 hU' hU₁') (fun w => (hU₁' w).trans (hmem' _).symm)
    (hcl h.1.2 hU hU₂) (fun w => (hU₂ w).trans (hmem _).symm)
    (hcl h'.1.2 hU' hU₂') (fun w => (hU₂' w).trans (hmem' _).symm)
    hP₁ hP₂ Φ hΦ0 hΦ hΦ1 hT hsW hsW' hsY hsY'
  rw [← hsum]
  obtain ⟨χD, hχD⟩ := Manifold.exists_diffeomorph_opens (j := χ) (V := Z.boundaryPart U)
    (U := Z'.boundaryPart U') (fun x _ => χ.isLocalDiffeomorph x) χ.injective.injOn
    (ext fun x => ⟨fun ⟨y, hy, e⟩ => e ▸ (hUU' y).1 hy,
      fun hx => ⟨χ.symm x, (hUU' _).2 (by rwa [χ.apply_symm_apply]), χ.apply_symm_apply x⟩⟩)
  let a : C((Z.restrict U hU).carrier, D) := ⟨fun z => ⟨K z.1, (hmem _).2 z.2⟩,
    (hKc.comp continuous_subtype_val).subtype_mk _⟩
  let a' : C((Z'.restrict U' hU').carrier, D) := ⟨fun z => ⟨K' z.1, (hmem' _).2 z.2⟩,
    (hKc'.comp continuous_subtype_val).subtype_mk _⟩
  refine (signatureIn_eq_sub_of_slit (W := Z.restrict U hU) (W' := Z'.restrict U' hU') hE hO hDi
    χD (Manifold.Orientation.preserves_restrictOpens_of_comp hχD
      (χD.contMDiff.mdifferentiable (by simp))
      (fun x _ => χ.contMDiff.mdifferentiable (by simp) x) fun x _ => hχ x)
    (isClosed_empty) (a := a) (a' := a') isOpen_univ ?_ (fun w => by simp) (fun w => by simp)
    (fun z z' e => Subtype.ext (hKi (congrArg Subtype.val e)))
    (fun z z' e => Subtype.ext (hKi' (congrArg Subtype.val e))) ?_ ?_ ?_ hs hs').symm
  · rintro ⟨v, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩⟩ -
    exacts [Or.inl ⟨⟨z, hz⟩, rfl⟩, Or.inr ⟨⟨z, hz⟩, rfl⟩]
  · intro z z' _
    constructor
    · intro e
      obtain ⟨t, e₁, e₂⟩ := (hKag z.1 z'.1).1 (congrArg Subtype.val e)
      have ht : t ∈ Z.boundaryPart U := by
        show Z.collar (Manifold.halfLineMk 0, t) ∈ U
        rw [← e₁]
        exact z.2
      refine ⟨⟨t, ht⟩, Subtype.ext e₁, Subtype.ext (e₂.trans ?_)⟩
      show Z'.collar (Manifold.halfLineMk 0, χ t) =
        Z'.collar (Manifold.halfLineMk 0, (χD ⟨t, ht⟩).1)
      rw [hχD]
    · rintro ⟨t, rfl, rfl⟩
      refine Subtype.ext ?_
      show K _ = K' (Z'.collar (Manifold.halfLineMk 0, (χD t).1))
      rw [hχD]
      exact (hKag _ _).2 ⟨t.1, rfl, rfl⟩
  · exact IsOrientedOnCore.restrict (W := Z) (a := ⟨K, hKc⟩)
      (fun z hz => hKl z (notMem_collar_image_of_mem_core Z hz)) hU a fun _ => rfl
  · exact restrictOpens_neg Z'.orientation U' ▸
      IsOrientedOnCore.restrict (W := Z') (a := ⟨K', hKc'⟩)
      (fun z hz => hKl' z fun ⟨q, hq', e⟩ => hz (by
        rw [← e]
        exact Z'.boundary_eq.ge ⟨(q.1, χ q.2), hq', rfl⟩)) hU' a' fun _ => rfl

end BordismPresentation.SignatureLayer
