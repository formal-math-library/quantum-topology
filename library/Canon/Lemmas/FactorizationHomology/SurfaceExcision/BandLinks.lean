/-
Chains of functions on a product with the line, each agreeing with the next on a band.
-/
import Canon.Lemmas.Topology.BandBridge
import Canon.Lemmas.Topology.CylinderBand
import Canon.Lemmas.Topology.Separating
import Mathlib.Analysis.Convex.Contractible

/-!
# Linking two heights through bands

Two height functions on a space, each component of which is a plane or a cylinder with both
heights as projections, are linked by three steps: in each step two functions that differ from
the given ones by homeomorphisms of the components agree on an open set, which carries, over a
short interval of values, all of the space or one contractible piece of each component.  On a
cylinder the two heights have to tend to infinity at the same end.

## Main definitions

* `FactorizationHomology.IsBandLink`: two functions linked over a band of values.
* `FactorizationHomology.IsBandChain`: three links, over bands around `0`, `5` and `0`.

## Main results

* `FactorizationHomology.exists_isBandChain`: the chain between two heights.
-/

open Filter Set Topology

noncomputable section

namespace FactorizationHomology

variable {N M : Type*} [TopologicalSpace N] [TopologicalSpace M]

/-- Over the band `B` of values of `X`, the set `O` either contains all of `C` or meets the part
of `C` over every open interval in `B` in a contractible piece of a contractible space. -/
def IsBandLarge (C : Set N) (X : N → ℝ) (B : Set ℝ) (O : Set N) : Prop :=
  C ∩ X ⁻¹' B ⊆ O ∨ ∀ J ⊆ B, IsOpen J → J.OrdConnected → J.Nonempty →
    ContractibleSpace ↥(C ∩ X ⁻¹' J) ∧ ContractibleSpace ↥(C ∩ X ⁻¹' J ∩ O)

/-- The functions `X` and `X'` agree on `C ∩ O`, which is large in `C` over the band `B` for both
of them. -/
structure IsBandLink (C : Set N) (X X' : N → ℝ) (B : Set ℝ) (O : Set N) : Prop where
  /-- The functions agree. -/
  eqOn : EqOn X X' (C ∩ O)
  /-- The set is large for the first function. -/
  left : IsBandLarge C X B O
  /-- The set is large for the second function. -/
  right : IsBandLarge C X' B O

/-- The band of values of half width `1 / 8` around `c`. -/
abbrev bandAround (c : ℝ) : Set ℝ :=
  Ioo (c - 1 / 8) (c + 1 / 8)

/-- Three links: `X` to `Y` over the band around `0`, `Y` to `Y'` over the band around `5`, and
`Y'` to `X'` over the band around `0`. -/
def IsBandChain (C : Set N) (X Y Y' X' : N → ℝ) : Prop :=
  ∃ O₁ O₂ O₃ : Set N, (IsOpen O₁ ∧ IsOpen O₂ ∧ IsOpen O₃) ∧
    IsBandLink C X Y (bandAround 0) O₁ ∧ IsBandLink C Y Y' (bandAround 5) O₂ ∧
      IsBandLink C Y' X' (bandAround 0) O₃

variable {C : Set N} {B : Set ℝ} {X X' Y Y' : N → ℝ} {O O' : Set N}

theorem IsBandLarge.congr (h : IsBandLarge C X B O) (hO : C ∩ O = C ∩ O') :
    IsBandLarge C X B O' := by
  refine h.imp (fun h x hx => ?_) fun h J hJB hJo hJc hJ => ?_
  · exact (hO ▸ (⟨hx.1, h hx⟩ : x ∈ C ∩ O) : x ∈ C ∩ O').2
  · have he : C ∩ X ⁻¹' J ∩ O' = C ∩ X ⁻¹' J ∩ O := by
      rw [inter_right_comm, ← hO, inter_right_comm]
    exact ⟨(h J hJB hJo hJc hJ).1, he ▸ (h J hJB hJo hJc hJ).2⟩

theorem IsBandLink.congr (h : IsBandLink C X X' B O) (hO : C ∩ O = C ∩ O') :
    IsBandLink C X X' B O' :=
  ⟨hO ▸ h.eqOn, h.left.congr hO, h.right.congr hO⟩

/-- An open embedding carries a set that is large to one that is large in the image. -/
theorem IsBandLarge.image {XM : M → ℝ} {OM : Set M} (h : IsBandLarge univ XM B OM) (ι : M → N)
    (hι : IsEmbedding ι) (hX : ∀ z, X (ι z) = XM z) :
    IsBandLarge (range ι) X B (ι '' OM) := by
  have hrange : ∀ J : Set ℝ, range ι ∩ X ⁻¹' J = ι '' (univ ∩ XM ⁻¹' J) := fun J => by
    ext x
    constructor
    · rintro ⟨⟨z, rfl⟩, hz⟩
      exact ⟨z, ⟨trivial, (hX z ▸ hz : XM z ∈ J)⟩, rfl⟩
    · rintro ⟨z, ⟨-, hz⟩, rfl⟩
      exact ⟨mem_range_self z, show X (ι z) ∈ J by rw [hX]; exact hz⟩
  refine h.imp (fun h => ?_) fun h J hJB hJo hJc hJ => ?_
  · rw [hrange]
    exact image_mono h
  · obtain ⟨h₁, h₂⟩ := h J hJB hJo hJc hJ
    rw [hrange, ← image_inter hι.injective]
    exact ⟨(hι.homeomorphImage _).symm.contractibleSpace,
      (hι.homeomorphImage _).symm.contractibleSpace⟩

/-- An open embedding carries a chain to a chain in the image. -/
theorem IsBandChain.image {XM YM YM' XM' : M → ℝ} (h : IsBandChain univ XM YM YM' XM')
    (ι : M → N) (hι : IsOpenEmbedding ι) (hX : ∀ z, X (ι z) = XM z) (hY : ∀ z, Y (ι z) = YM z)
    (hY' : ∀ z, Y' (ι z) = YM' z) (hX' : ∀ z, X' (ι z) = XM' z) :
    IsBandChain (range ι) X Y Y' X' := by
  obtain ⟨O₁, O₂, O₃, ⟨h₁, h₂, h₃⟩, l₁, l₂, l₃⟩ := h
  have hlink : ∀ {A A' : N → ℝ} {AM AM' : M → ℝ} {B : Set ℝ} {OM : Set M},
      IsBandLink univ AM AM' B OM → (∀ z, A (ι z) = AM z) → (∀ z, A' (ι z) = AM' z) →
        IsBandLink (range ι) A A' B (ι '' OM) := by
    intro A A' AM AM' B OM l hA hA'
    refine ⟨?_, l.left.image ι hι.isEmbedding hA, l.right.image ι hι.isEmbedding hA'⟩
    rintro x ⟨-, z, hz, rfl⟩
    rw [hA, hA', l.eqOn ⟨trivial, hz⟩]
  exact ⟨ι '' O₁, ι '' O₂, ι '' O₃, ⟨hι.isOpenMap _ h₁, hι.isOpenMap _ h₂, hι.isOpenMap _ h₃⟩,
    hlink l₁ hX hY, hlink l₂ hY hY', hlink l₃ hY' hX'⟩

/-! ## The plane -/

/-- The open square of side `1` around the origin. -/
private abbrev square : Set ℂ :=
  Complex.re ⁻¹' Ioo (-(1 / 2)) (1 / 2) ∩ Complex.im ⁻¹' Ioo (-(1 / 2)) (1 / 2)

private theorem norm_le_one_of_mem_square {z : ℂ} (hz : z ∈ square) : ‖z‖ ≤ 1 := by
  have hr := abs_lt.2 hz.1
  have hi := abs_lt.2 hz.2
  linarith [Complex.norm_le_abs_re_add_abs_im z]

private theorem convex_im_preimage {J : Set ℝ} (hJ : J.OrdConnected) :
    Convex ℝ (Complex.im ⁻¹' J) :=
  hJ.convex.linear_preimage Complex.imLm

private theorem contractibleSpace_strip {J : Set ℝ} (hJ : J.OrdConnected) (hne : J.Nonempty) :
    ContractibleSpace ↥(Complex.im ⁻¹' J) :=
  (convex_im_preimage hJ).contractibleSpace ⟨⟨0, hne.some⟩, hne.some_mem⟩

private theorem contractibleSpace_square_inter {J : Set ℝ} (hJ : J.OrdConnected)
    (hJB : J ⊆ Ioo (-(1 / 2)) (1 / 2)) (hne : J.Nonempty) :
    ContractibleSpace ↥(square ∩ Complex.im ⁻¹' J) :=
  (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    (convex_im_preimage ordConnected_Ioo)).inter (convex_im_preimage hJ) |>.contractibleSpace
      ⟨⟨0, hne.some⟩, ⟨by constructor <;> norm_num, hJB hne.some_mem⟩, hne.some_mem⟩

/-- A set that is large in the plane for the height `im ∘ m`: the image of the square under `k`,
on which this height is an increasing affine function of the imaginary part. -/
private theorem isBandLarge_image_square (m k : ℂ ≃ₜ ℂ) {c r : ℝ} (hr : 0 < r)
    (hmk : ∀ z ∈ square, (m (k z)).im = c + r * z.im) {B : Set ℝ}
    (hB : B ⊆ (fun t => c + r * t) '' Ioo (-(1 / 2)) (1 / 2)) :
    IsBandLarge univ (fun z => (m z).im) B (k '' square) := by
  refine .inr fun J hJB _ hJc hJ => ⟨?_, ?_⟩
  · rw [univ_inter]
    have := contractibleSpace_strip hJc hJ
    exact (m.subtype (p := fun z => z ∈ (fun z => (m z).im) ⁻¹' J)
      (q := fun w => w ∈ Complex.im ⁻¹' J) fun _ => Iff.rfl).contractibleSpace
  · have hmono : Monotone fun t : ℝ => c + r * t := fun a b hab => by
      linarith [mul_le_mul_of_nonneg_left hab hr.le]
    have he : univ ∩ (fun z => (m z).im) ⁻¹' J ∩ k '' square =
        k '' (square ∩ Complex.im ⁻¹' ((fun t => c + r * t) ⁻¹' J ∩ Ioo (-(1 / 2)) (1 / 2))) := by
      ext x
      constructor
      · rintro ⟨⟨-, hx⟩, z, hz, rfl⟩
        exact ⟨z, ⟨hz, by simpa [hmk z hz] using hx, hz.2⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hzJ, -⟩, rfl⟩
        exact ⟨⟨trivial, by simpa [hmk z hz] using hzJ⟩, z, hz, rfl⟩
    rw [he]
    obtain ⟨t, ht, hts⟩ := hB (hJB hJ.some_mem)
    have := contractibleSpace_square_inter ((hJc.preimage_mono hmono).inter ordConnected_Ioo)
      inter_subset_right ⟨t, show c + r * t ∈ J by
        rw [show c + r * t = hJ.some from hts]; exact hJ.some_mem, ht⟩
    exact (k.isEmbedding.homeomorphImage _).symm.contractibleSpace

/-- Two heights on the plane are linked through bands. -/
theorem exists_isBandChain_plane (K : ℂ ≃ₜ ℂ) : ∃ m m' : ℂ ≃ₜ ℂ,
    IsBandChain univ Complex.im (fun z => (m z).im) (fun z => (m' z).im) fun z => (K z).im := by
  obtain ⟨m, m', f, hm, hm', hmf, hm'f⟩ := K.exists_band_bridge
  have hopen : IsOpen square := (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)
  have hm'f' : ∀ z : ℂ, ‖z‖ ≤ 1 → (m' (f z)).im = 5 + 1 / 4 * z.im := fun z hz => by
    rcases hm'f with h | h <;> rw [h z hz] <;> simp <;> ring
  have hmf' : ∀ z : ℂ, ‖z‖ ≤ 1 → (m (f z)).im = 5 + 1 / 4 * z.im := fun z hz => by
    rw [hmf z hz]
    simp
    ring
  have hB₀ : bandAround 0 ⊆ (fun t => (0 : ℝ) + 1 * t) '' Ioo (-(1 / 2)) (1 / 2) := fun t ht =>
    ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩
  have hB₅ : bandAround 5 ⊆ (fun t => (5 : ℝ) + 1 / 4 * t) '' Ioo (-(1 / 2)) (1 / 2) := fun t ht =>
    ⟨4 * (t - 5), ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have hK : ∀ z ∈ square, m' (K.symm z) = z := fun z hz => by
    rw [hm' _ (by simpa using norm_le_one_of_mem_square hz), K.apply_symm_apply]
  refine ⟨m, m', square, f '' square, K.symm '' square,
    ⟨hopen, f.isOpenMap _ hopen, K.symm.isOpenMap _ hopen⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun z hz => congrArg Complex.im (hm z (norm_le_one_of_mem_square hz.2)).symm
  · simpa using isBandLarge_image_square (Homeomorph.refl ℂ) (Homeomorph.refl ℂ) one_pos
      (c := 0) (by simp) hB₀
  · simpa using isBandLarge_image_square m (Homeomorph.refl ℂ) one_pos (c := 0)
      (fun z hz => by simp [hm z (norm_le_one_of_mem_square hz)]) hB₀
  · rintro _ ⟨-, z, hz, rfl⟩
    exact (hmf' z (norm_le_one_of_mem_square hz)).trans
      (hm'f' z (norm_le_one_of_mem_square hz)).symm
  · exact isBandLarge_image_square m f (by norm_num)
      (fun z hz => hmf' z (norm_le_one_of_mem_square hz)) hB₅
  · exact isBandLarge_image_square m' f (by norm_num)
      (fun z hz => hm'f' z (norm_le_one_of_mem_square hz)) hB₅
  · rintro _ ⟨-, z, hz, rfl⟩
    show (m' (K.symm z)).im = (K (K.symm z)).im
    rw [hK z hz, K.apply_symm_apply]
  · exact isBandLarge_image_square m' K.symm one_pos (c := 0)
      (fun z hz => by simp [hK z hz]) hB₀
  · exact isBandLarge_image_square K K.symm one_pos (c := 0) (by simp) hB₀

/-! ## The cylinder -/

/-- Two heights on the cylinder that tend to infinity at the same end are linked through bands. -/
theorem exists_isBandChain_cylinder (K : Circle × ℝ ≃ₜ Circle × ℝ)
    (hK : Tendsto (Prod.snd ∘ K) (comap Prod.snd atTop) atTop) :
    ∃ m m' : Circle × ℝ ≃ₜ Circle × ℝ, IsBandChain univ Prod.snd (fun z => (m z).2)
      (fun z => (m' z).2) fun z => (K z).2 := by
  obtain ⟨m', b, hlow, hhigh, -, hb⟩ := Homeomorph.exists_band_straightening K hK
  obtain ⟨ψ, hψlow, hψhigh⟩ :=
    Homeomorph.exists_bridge_real (a := 1) (b := b + 2) (c := 2) hb one_lt_two
  have hψhigh' : ∀ t, b + 2 ≤ t → ψ t = t - b := fun t ht => by rw [hψhigh t ht]; ring
  refine ⟨(Homeomorph.refl Circle).prodCongr ψ, m', Prod.snd ⁻¹' bandAround 0,
    Prod.snd ⁻¹' Ioi (b + 2), (fun z => (K z).2) ⁻¹' bandAround 0,
    ⟨isOpen_Ioo.preimage continuous_snd, isOpen_Ioi.preimage continuous_snd,
      isOpen_Ioo.preimage (continuous_snd.comp K.continuous)⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact fun z hz => (hψlow _ (by linarith [hz.2.2])).symm
  · exact .inl fun z hz => hz.2
  · refine .inl fun z hz => ?_
    have hz' : ψ z.2 ∈ bandAround 0 := hz.2
    show z.2 ∈ bandAround 0
    rwa [ψ.injective (hψlow _ (by linarith [hz'.2]))] at hz'
  · exact fun z hz => (hψhigh' _ (le_of_lt hz.2)).trans (hhigh z (le_of_lt hz.2)).symm
  · refine .inl fun z hz => ?_
    have hz' : ψ z.2 ∈ bandAround 5 := hz.2
    show b + 2 < z.2
    have he : ψ.toEquiv (ψ z.2 + b) = ψ z.2 :=
      (hψhigh' _ (by linarith [hz'.1])).trans (by ring)
    have := ψ.injective he
    linarith [hz'.1]
  · refine .inl fun z hz => ?_
    -- the part above the level `b + 2` goes onto the part above the level `2`
    have hpre : IsPreconnected ((univ : Set Circle) ×ˢ Ioi (2 : ℝ)) :=
      isPreconnected_univ.prod isPreconnected_Ioi
    have hin : (univ : Set Circle) ×ˢ Ioi (2 : ℝ) ⊆ m' '' (Prod.snd ⁻¹' Ioi (b + 2)) := by
      refine hpre.subset_left_of_subset_union
        (m'.isOpenMap _ (isOpen_Ioi.preimage continuous_snd))
        (m'.isClosedMap _ (isClosed_Ici.preimage continuous_snd)).isOpen_compl
        (disjoint_compl_right_iff_subset.2 (image_mono fun w hw => le_of_lt (mem_Ioi.1 hw)))
        (fun v hv => ?_) ⟨m' (1, b + 3), ⟨trivial, ?_⟩, mem_image_of_mem _ ?_⟩
      · by_cases h : v ∈ m' '' (Prod.snd ⁻¹' Ici (b + 2))
        · obtain ⟨w, hw, rfl⟩ := h
          refine .inl (mem_image_of_mem _ (show b + 2 < w.2 from lt_of_le_of_ne hw fun he => ?_))
          linarith [mem_Ioi.1 hv.2, hhigh w hw, he]
        · exact .inr h
      · show (2 : ℝ) < (m' (1, b + 3)).2
        rw [hhigh (1, b + 3) (by linarith)]
        linarith
      · show b + 2 < b + 3
        linarith
    obtain ⟨w, hw, hwz⟩ := hin ⟨trivial, (show (2 : ℝ) < (m' z).2 by linarith [hz.2.1])⟩
    exact m'.injective hwz ▸ hw
  · exact fun z hz => congrArg Prod.snd (hlow z (by linarith [hz.2.2]))
  · refine .inl fun z hz => ?_
    have hz' : (m' z).2 ∈ bandAround 0 := hz.2
    show (K z).2 ∈ bandAround 0
    have h := hlow (K.symm (m' z)) (by rw [K.apply_symm_apply]; linarith [hz'.2])
    rw [K.apply_symm_apply] at h
    rw [← m'.injective h, K.apply_symm_apply]
    exact hz'
  · exact .inl fun z hz => hz.2

/-! ## All components -/

/-- A set is a plane or a cylinder with the given height as projection. -/
def HasHeightCoordinates (C : Set N) (X : N → ℝ) : Prop :=
  (∃ c : C ≃ₜ ℝ × ℝ, ∀ z, (c z).2 = X z) ∨ ∃ c : C ≃ₜ Circle × ℝ, ∀ z, (c z).2 = X z

/-- On one plane or cylinder two heights, which tend to infinity at the same end in the second
case, are linked after homeomorphisms. -/
private theorem exists_isBandChain_piece (hC : IsOpen C) (hX : HasHeightCoordinates C X)
    (hX' : HasHeightCoordinates C X')
    (hend : ContractibleSpace C ∨ ∃ t, ∀ x ∈ C, X' x ≤ 0 → X x ≤ t) :
    ∃ ψ ψ' : C ≃ₜ C, ∀ Y Y' : N → ℝ, (∀ z : C, Y z = X (ψ z)) → (∀ z : C, Y' z = X' (ψ' z)) →
      IsBandChain C X Y Y' X' := by
  rcases hX with ⟨c, hc⟩ | ⟨c, hc⟩ <;> rcases hX' with ⟨c', hc'⟩ | ⟨c', hc'⟩
  · let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
    have he : ∀ p : ℝ × ℝ, (e.symm p).im = p.2 := fun p => rfl
    let d : C ≃ₜ ℂ := c.trans e.symm
    let d' : C ≃ₜ ℂ := c'.trans e.symm
    have hd : ∀ z, (d z).im = X z := fun z => (he _).trans (hc z)
    have hd' : ∀ z, (d' z).im = X' z := fun z => (he _).trans (hc' z)
    obtain ⟨m, m', h⟩ := exists_isBandChain_plane (d.symm.trans d')
    refine ⟨d.trans (m.trans d.symm), d.trans (m'.trans d'.symm), fun Y Y' hY hY' => ?_⟩
    have := h.image (X := X) (Y := Y) (Y' := Y') (X' := X') (fun z => (d.symm z : N))
      (hC.isOpenEmbedding_subtypeVal.comp d.symm.isOpenEmbedding)
      (fun z => by rw [← hd, d.apply_symm_apply])
      (fun z => by rw [hY, ← hd]; simp)
      (fun z => by rw [hY', ← hd']; simp)
      (fun z => by rw [← hd']; rfl)
    rwa [show range (fun z => (d.symm z : N)) = C by
      rw [range_comp', d.symm.surjective.range_eq, image_univ, Subtype.range_coe]] at this
  · have : ContractibleSpace (Circle × ℝ) := (c'.symm.trans c).contractibleSpace
    exact absurd this (Circle.not_contractibleSpace_circle_prod ℝ)
  · have : ContractibleSpace (Circle × ℝ) := (c.symm.trans c').contractibleSpace
    exact absurd this (Circle.not_contractibleSpace_circle_prod ℝ)
  · obtain ⟨t, ht⟩ := hend.resolve_left fun h =>
      Circle.not_contractibleSpace_circle_prod ℝ c.symm.contractibleSpace
    let K : Circle × ℝ ≃ₜ Circle × ℝ := c.symm.trans c'
    have hK : Tendsto (Prod.snd ∘ K) (comap Prod.snd atTop) atTop := by
      refine ((Homeomorph.tendsto_snd_atTop_or_atBot K).resolve_right fun h => ?_).1
      have : NeBot (comap (Prod.snd : Circle × ℝ → ℝ) atTop) := comap_neBot fun U hU =>
        ⟨(1, (Filter.nonempty_of_mem hU).choose), (Filter.nonempty_of_mem hU).choose_spec⟩
      obtain ⟨z, hz, hzt⟩ := ((h.1.eventually (eventually_le_atBot (0 : ℝ))).and
        ((eventually_gt_atTop t).comap Prod.snd)).exists
      have := ht (c.symm z) (c.symm z).2 ((hc' (c.symm z)).symm.trans_le hz)
      rw [← hc, c.apply_symm_apply] at this
      exact this.not_gt hzt
    obtain ⟨m, m', h⟩ := exists_isBandChain_cylinder K hK
    refine ⟨c.trans (m.trans c.symm), c.trans (m'.trans c'.symm), fun Y Y' hY hY' => ?_⟩
    have := h.image (X := X) (Y := Y) (Y' := Y') (X' := X') (fun z => (c.symm z : N))
      (hC.isOpenEmbedding_subtypeVal.comp c.symm.isOpenEmbedding)
      (fun z => by rw [← hc, c.apply_symm_apply])
      (fun z => by rw [hY, ← hc]; simp)
      (fun z => by rw [hY', ← hc']; simp)
      (fun z => by rw [← hc']; rfl)
    rwa [show range (fun z => (c.symm z : N)) = C by
      rw [range_comp', c.symm.surjective.range_eq, image_univ, Subtype.range_coe]] at this

/-- Homeomorphisms of the components glue to a homeomorphism of a locally connected space. -/
theorem exists_homeomorph_of_connectedComponent [LocallyConnectedSpace N]
    (r : ConnectedComponents N → N) (hr : ∀ i, ConnectedComponents.mk (r i) = i)
    (e : ∀ i, connectedComponent (r i) ≃ₜ connectedComponent (r i)) :
    ∃ Φ : N ≃ₜ N, ∀ i (z : connectedComponent (r i)), Φ z = e i z := by
  have hS : ∀ x : N, ∃ i, connectedComponent (r i) ∈ 𝓝 x := fun x =>
    ⟨ConnectedComponents.mk x, isOpen_connectedComponent.mem_nhds
      (ConnectedComponents.coe_eq_coe'.1 (hr _).symm)⟩
  have heq : ∀ i j x, x ∈ connectedComponent (r i) → x ∈ connectedComponent (r j) → i = j :=
    fun i j x hi hj => (hr i).symm.trans ((ConnectedComponents.coe_eq_coe'.2 hi).symm.trans
      ((ConnectedComponents.coe_eq_coe'.2 hj).trans (hr j)))
  let glue (f : ∀ i, connectedComponent (r i) ≃ₜ connectedComponent (r i)) : C(N, N) :=
    ContinuousMap.liftCover _
      (fun i => ⟨fun z => (f i z : N), continuous_subtype_val.comp (f i).continuous⟩)
      (fun i j x hi hj => by obtain rfl := heq i j x hi hj; rfl) hS
  have hg : ∀ f i (z : connectedComponent (r i)), glue f z = f i z := fun f i z => by
    simp [glue, ContinuousMap.liftCover_coe]
  have hinv : ∀ f x, glue f (glue (fun i => (f i).symm) x) = x := fun f x => by
    obtain ⟨i, hi⟩ := hS x
    rw [hg _ i ⟨x, mem_of_mem_nhds hi⟩, hg, Homeomorph.apply_symm_apply]
  exact ⟨{ toFun := glue e
           invFun := glue fun i => (e i).symm
           left_inv := fun x => hinv (fun i => (e i).symm) x
           right_inv := hinv e }, hg e⟩

/-- **The chain between two heights.**  If every component is a plane or a cylinder for both
heights, and on every cylinder they tend to infinity at the same end, then they are linked after
two homeomorphisms of the space. -/
theorem exists_isBandChain [LocallyConnectedSpace N] {X X' : N → ℝ}
    (hX : ∀ x, HasHeightCoordinates (connectedComponent x) X)
    (hX' : ∀ x, HasHeightCoordinates (connectedComponent x) X')
    (hend : ∀ x₀ : N, ContractibleSpace (connectedComponent x₀) ∨
      ∃ t, ∀ x ∈ connectedComponent x₀, X' x ≤ 0 → X x ≤ t) :
    ∃ Φ Φ' : N ≃ₜ N, ∃ O₁ O₂ O₃ : TopologicalSpace.Opens N, ∀ x,
      IsBandLink (connectedComponent x) X (fun z => X (Φ z)) (bandAround 0) O₁ ∧
        IsBandLink (connectedComponent x) (fun z => X (Φ z)) (fun z => X' (Φ' z))
          (bandAround 5) O₂ ∧
        IsBandLink (connectedComponent x) (fun z => X' (Φ' z)) X' (bandAround 0) O₃ := by
  choose r hr using fun i : ConnectedComponents N => ConnectedComponents.surjective_coe i
  choose ψ ψ' hψ using fun i => exists_isBandChain_piece isOpen_connectedComponent (hX (r i))
    (hX' (r i)) (hend (r i))
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_connectedComponent r hr ψ
  obtain ⟨Φ', hΦ'⟩ := exists_homeomorph_of_connectedComponent r hr ψ'
  choose O₁ O₂ O₃ hO h₁ h₂ h₃ using fun i => hψ i (fun z => X (Φ z)) (fun z => X' (Φ' z))
    (fun z => congrArg X (hΦ i z)) (fun z => congrArg X' (hΦ' i z))
  let union (O : ConnectedComponents N → Set N) (hO : ∀ i, IsOpen (O i)) :
      TopologicalSpace.Opens N :=
    ⟨⋃ i, connectedComponent (r i) ∩ O i,
      isOpen_iUnion fun i => isOpen_connectedComponent.inter (hO i)⟩
  refine ⟨Φ, Φ', union O₁ fun i => (hO i).1, union O₂ fun i => (hO i).2.1,
    union O₃ fun i => (hO i).2.2, fun x => ?_⟩
  have hx : connectedComponent x = connectedComponent (r (ConnectedComponents.mk x)) :=
    connectedComponent_eq (ConnectedComponents.coe_eq_coe'.1 (hr _))
  have hinter : ∀ (O : ConnectedComponents N → Set N) (hO : ∀ i, IsOpen (O i)),
      connectedComponent x ∩ O (ConnectedComponents.mk x) =
        connectedComponent x ∩ (union O hO : Set N) := fun O hO => by
    ext y
    refine ⟨fun hy => ⟨hy.1, mem_iUnion.2 ⟨_, hx ▸ hy.1, hy.2⟩⟩, fun ⟨hy, hyO⟩ => ⟨hy, ?_⟩⟩
    obtain ⟨i, hyi, hyO⟩ := mem_iUnion.1 hyO
    have : ConnectedComponents.mk x = i := by
      rw [← hr i, ← ConnectedComponents.coe_eq_coe'.2 hyi, ConnectedComponents.coe_eq_coe']
      exact (connectedComponent_eq hy) ▸ mem_connectedComponent
    exact this ▸ hyO
  exact ⟨(hx ▸ h₁ _ : IsBandLink (connectedComponent x) _ _ _ _).congr (hinter O₁ fun i => (hO i).1),
    (hx ▸ h₂ _ : IsBandLink (connectedComponent x) _ _ _ _).congr (hinter O₂ fun i => (hO i).2.1),
    (hx ▸ h₃ _ : IsBandLink (connectedComponent x) _ _ _ _).congr (hinter O₃ fun i => (hO i).2.2)⟩

end FactorizationHomology

end
