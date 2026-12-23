/-
Standard handlebodies side by side in a larger one, and their bilinear map of state spaces.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.AxisMaps
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured

/-!
# Standard handlebodies side by side

A standard handlebody of genus `g` is moved by a diffeomorphism of space, a product of maps of the
coordinates that shifts the part round the holes by `3 p`, into the standard handlebody of every
genus `G ≥ p + g`.  Such an embedding carries the radical beside a link outside its range into the
radical, so the union of skeins under two of them with disjoint ranges descends to the state
spaces, and it takes two links coloured by powers of `v` to such a link.

## Main results

* `Canon.BHMVPlanar.exists_juxtaposeEmbedding`;
* `Canon.BHMVPlanar.exists_bilinear_of_union`;
* `Canon.BHMVPlanar.mkQ_union_mem_vLattice`.
-/

noncomputable section

open Set Function Real
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {genera genera' : List ℕ} {R : Type*} [CommRing R] (A : Rˣ)

/-- A point moved by a product of maps of the coordinates into the larger handlebody. -/
lemma axisMap_mem_handlebody {g p G : ℕ} (hg : 0 < g) (hG : p + g ≤ G) {u v : ℝ → ℝ}
    (hu : StrictMono u) (hv : StrictMono v)
    (huab : ∀ t ∈ Icc (9 / 5 : ℝ) (3 * g + 6 / 5), u t = t + 3 * p)
    (hvab : ∀ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), v t = t)
    (hur : ∀ t : ℝ, |t| ≤ 3 * g + 2 → u t ∈ Ioo (3 * p + 17 / 10 : ℝ) (3 * p + 3 * g + 13 / 10))
    (hvr : ∀ t : ℝ, |t| ≤ 3 * g + 2 → v t ∈ Ioo (-(8 / 5) : ℝ) (8 / 5))
    {x : Space} (hx : x ∈ standardHandlebodyUnion [g]) :
    axisMap u v id x ∈ standardHandlebodyUnion [G] ∧
      axisMap u v id x 0 ∈ Ioo (3 * p + 17 / 10 : ℝ) (3 * p + 3 * g + 13 / 10) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = !₂[a, b, c] :=
    ⟨x 0, x 1, x 2, by ext i; fin_cases i <;> simp⟩
  obtain ⟨hR, hh, hz⟩ := mem_handlebody_iff.1 hx
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hGr : (p : ℝ) + g ≤ G := by exact_mod_cast hG
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have ha : |a| ≤ 3 * g + 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg b]) (by linarith)
  have hb : |b| ≤ 3 * g + 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by linarith)
  obtain ⟨hua, hua'⟩ := hur a ha
  obtain ⟨hvb, hvb'⟩ := hvr b hb
  have e : axisMap u v id !₂[a, b, c] = !₂[u a, v b, c] := by
    ext i; fin_cases i <;> simp
  refine ⟨?_, by simpa [e] using hur a ha⟩
  rw [e, mem_handlebody_iff]
  refine ⟨?_, fun k => ?_, hz⟩
  · have h₁ : u a ^ 2 ≤ (3 * G + 13 / 10 : ℝ) ^ 2 := by nlinarith
    have h₂ : v b ^ 2 ≤ (8 / 5 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hsq : ∀ r w : ℝ, 1 < |r| → 1 < r ^ 2 + w ^ 2 := fun r w h => by
    nlinarith [sq_nonneg w, sq_abs r]
  have hsq' : ∀ r w : ℝ, 1 < |w| → 1 < r ^ 2 + w ^ 2 := fun r w h => by
    linarith [hsq w r h]
  rcases lt_or_ge (k : ℕ) p with h | h
  · have hk : (k : ℝ) + 1 ≤ p := by exact_mod_cast h
    exact hsq _ _ (lt_abs.2 (.inl (by simp only [petalCentre]; linarith)))
  rcases le_or_gt (p + g) k with h' | h'
  · have hk : (p : ℝ) + g ≤ k := by exact_mod_cast h'
    exact hsq _ _ (lt_abs.2 (.inr (by simp only [petalCentre]; linarith)))
  obtain ⟨i, hi⟩ : ∃ i : Fin g, (k : ℕ) = p + i := ⟨⟨k - p, by omega⟩, by simp; omega⟩
  have hc : petalCentre k = petalCentre i + 3 * p := by
    simp only [petalCentre, hi, Nat.cast_add]; ring
  have hi₀ : (3 : ℝ) ≤ petalCentre i ∧ petalCentre i ≤ 3 * g := by
    have h₀ : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have h₁ : (i : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
    simp only [petalCentre]; constructor <;> linarith
  by_cases hb' : |b| < 3 / 2
  · obtain ⟨b₁, b₂⟩ := abs_lt.1 hb'
    rw [hvab b ⟨b₁.le, b₂.le⟩, hc]
    rcases lt_or_ge a (9 / 5) with h₁ | h₁
    · have := hu h₁
      rw [huab _ ⟨le_rfl, by linarith⟩] at this
      exact hsq _ _ (lt_abs.2 (.inr (by linarith)))
    rcases lt_or_ge (3 * (g : ℝ) + 6 / 5) a with h₂ | h₂
    · have := hu h₂
      rw [huab _ ⟨by linarith, le_rfl⟩] at this
      exact hsq _ _ (lt_abs.2 (.inl (by linarith)))
    rw [huab a ⟨h₁, h₂⟩, add_sub_add_right_eq_sub]
    exact hh i
  · refine hsq' _ _ (lt_abs.2 ?_)
    rcases le_abs.1 (not_lt.1 hb') with h₁ | h₁
    · have := hv.monotone h₁
      rw [hvab _ ⟨by norm_num, le_rfl⟩] at this
      exact .inl (by linarith)
    · have := hv.monotone (show b ≤ -(3 / 2) by linarith)
      rw [hvab _ ⟨le_rfl, by norm_num⟩] at this
      exact .inr (by linarith)

/-- An embedding that is the restriction of a diffeomorphism of space carries the radical beside a
link outside its range into the radical. -/
theorem unionMap_mem_pairingRadical {F G : Space → Space} (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F)
    (hG : ContMDiff (𝓡 3) (𝓡 3) ∞ G) (hGF : LeftInverse G F) (hFG : RightInverse G F)
    (hFo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) F)
    {f : standardHandlebodyUnion genera → standardHandlebodyUnion genera'}
    (hf : ∀ x, (f x : Space) = F x) (hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (hfo : IsOrientationPreserving (standardHandlebodyOrientation genera)
      (standardHandlebodyOrientation genera') f)
    (K : FramedLink (𝓡 3) (standardHandlebodyUnion genera')) (hK : Disjoint K.image (range f))
    {x : SkeinModule (standardHandlebodyOrientation genera) R A}
    (hx : x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera)) :
    SkeinModule.unionMap R A hfs hfi hfo K hK x ∈ pairingRadical R A
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion genera'))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation genera') := by
  rw [mem_pairingRadical]
  intro C hC
  have hd : Disjoint (inSpace K).image C.image := by
    rw [inSpace, FramedLink.image_map]
    exact (hC.mono_right (image_subset_range _ _)).symm
  have hC' : Disjoint ((inSpace K).union C hd).image
      (range (Subtype.val ∘ f : standardHandlebodyUnion genera → Space)) := by
    rw [FramedLink.image_union, disjoint_union_left, range_comp]
    refine ⟨?_, hC.mono_right (image_subset_range _ _)⟩
    rw [inSpace, FramedLink.image_map]
    exact Set.disjoint_image_of_injective Subtype.val_injective hK
  have hcs : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ f : _ → Space) :=
    contMDiff_subtype_val.comp hfs
  have hco := (isOrientationPreserving_standardHandlebodyOrientation genera').comp hfo
    (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp)) (hfs.mdifferentiable (by simp))
  have hcomp : (SkeinModule.unionMap R A contMDiff_subtype_val Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation genera') C hC).comp
      (SkeinModule.unionMap R A hfs hfi hfo K hK) =
      SkeinModule.unionMap R A hcs (Subtype.val_injective.comp hfi) hco
        ((inSpace K).union C hd) hC' := SkeinModule.hom_ext fun L => by
    rw [LinearMap.comp_apply, SkeinModule.unionMap_mk, SkeinModule.unionMap_mk,
      SkeinModule.unionMap_mk]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [inSpace, FramedLink.support_map, FramedLink.support_union, image_union,
      image_image, union_assoc]
    refine congrArg (· ∪ _) (image_congr fun z _ => (tangentMap_comp_at z
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      (hfs.mdifferentiableAt (by simp))).symm)
  rw [← LinearMap.comp_apply, hcomp]
  exact unionMap_eq_zero_of_mem_pairingRadical hF hG hGF hFG hFo (funext hf) hcs _ hco _ hC' hx

/-- The handlebody of genus `g` moved into that of genus `G`, shifted by `3 p` round its holes and
carrying the radical beside outside links into the radical. -/
theorem exists_juxtaposeEmbedding {g p G : ℕ} (hg : 0 < g) (hG : p + g ≤ G) :
    ∃ (u v : ℝ → ℝ) (f : standardHandlebodyUnion [g] → standardHandlebodyUnion [G])
      (hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
      (hfo : IsOrientationPreserving (standardHandlebodyOrientation [g])
        (standardHandlebodyOrientation [G]) f),
      ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ v ∧
      (∀ t ∈ Icc (9 / 5 : ℝ) (3 * g + 6 / 5), u t = t + 3 * p) ∧
      (∀ t ∈ Icc (-(3 / 2) : ℝ) (3 / 2), v t = t) ∧
      (∀ x, (f x : Space) = axisMap u v id x) ∧
      (∀ x, (f x : Space) 0 ∈ Ioo (3 * p + 17 / 10 : ℝ) (3 * p + 3 * g + 13 / 10)) ∧
      ∀ (K : FramedLink (𝓡 3) (standardHandlebodyUnion [G])) (hK : Disjoint K.image (range f))
        (x : SkeinModule (standardHandlebodyOrientation [g]) R A),
        x ∈ pairingRadical R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) →
        SkeinModule.unionMap R A hfs hfi hfo K hK x ∈ pairingRadical R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [G]))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [G]) := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨χ, χ', hχ, hχ', hl, hr, hd, hfix, hrange, -, -⟩ := exists_lineSqueeze
    (a := 9 / 5) (b := 3 * g + 6 / 5) (e := 1 / 10) (3 * g + 2) (by linarith) (by norm_num)
  obtain ⟨v, v', hv, hv', hvl, hvrr, hvd, hvfix, hvrange, -, -⟩ := exists_lineSqueeze
    (a := -(3 / 2)) (b := 3 / 2) (e := 1 / 10) (3 * g + 2) (by norm_num) (by norm_num)
  set u : ℝ → ℝ := fun t => χ t + 3 * p with hudef
  set u' : ℝ → ℝ := fun t => χ' (t - 3 * p) with hu'def
  have hu : ContDiff ℝ ∞ u := hχ.add contDiff_const
  have hu' : ContDiff ℝ ∞ u' := hχ'.comp (contDiff_id.sub contDiff_const)
  have hud : ∀ t, deriv u t = deriv χ t := fun t => deriv_add_const ..
  have hu0 : ∀ t, 0 < deriv u t := fun t => (hud t).symm ▸ hd t
  have hur : ∀ t : ℝ, |t| ≤ 3 * g + 2 →
      u t ∈ Ioo (3 * p + 17 / 10 : ℝ) (3 * p + 3 * g + 13 / 10) := fun t ht => by
    obtain ⟨h₁, h₂⟩ := hrange t ht
    simp only [u, mem_Ioo]
    constructor <;> linarith
  have hvr : ∀ t : ℝ, |t| ≤ 3 * g + 2 → v t ∈ Ioo (-(8 / 5) : ℝ) (8 / 5) := fun t ht => by
    obtain ⟨h₁, h₂⟩ := hvrange t ht
    constructor <;> linarith
  have huab : ∀ t ∈ Icc (9 / 5 : ℝ) (3 * g + 6 / 5), u t = t + 3 * p := fun t ht => by
    simp only [u, hfix t ht]
  have hmem := fun (x : standardHandlebodyUnion [g]) => axisMap_mem_handlebody hg hG
    (strictMono_of_deriv_pos hu0) (strictMono_of_deriv_pos hvd) huab hvfix hur hvr x.2
  let f : standardHandlebodyUnion [g] → standardHandlebodyUnion [G] :=
    fun x => ⟨axisMap u v id x, (hmem x).1⟩
  have hF := (contDiff_axisMap hu hv (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))).contMDiff
  have hGc := (contDiff_axisMap hu' hv' (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ))).contMDiff
  have hGF : LeftInverse (axisMap u' v' id) (axisMap u v id) :=
    axisMap_leftInverse (fun t => by simp [u, u', hl t]) hvl fun _ => rfl
  have hFG : RightInverse (axisMap u' v' id) (axisMap u v id) :=
    axisMap_leftInverse (fun t => by simp [u, u', hr (t - 3 * p)]) hvrr fun _ => rfl
  have hFo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (axisMap u v id) := isOrientationPreserving_axisMap hu hv contDiff_id fun r s t => by
    rw [deriv_id, mul_one]
    exact mul_pos (hu0 r) (hvd s)
  have hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ f univ x).1 ((hF.comp contMDiff_subtype_val) x)
  have hfi : Injective f := fun x y h =>
    Subtype.ext (hGF.injective (congrArg Subtype.val h :))
  have hfo : IsOrientationPreserving (standardHandlebodyOrientation [g])
      (standardHandlebodyOrientation [G]) f := fun x =>
    PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
      (isOrientationPreserving_standardHandlebodyOrientation _ _)
      ((hFo.comp (isOrientationPreserving_standardHandlebodyOrientation [g])
        (hF.mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) x)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hfs.mdifferentiableAt (by simp))
  exact ⟨u, v, f, hfs, hfi, hfo, hu, hv, huab, hvfix, fun _ => rfl, fun x => (hmem x).2,
    fun K hK x hx => unionMap_mem_pairingRadical A hF hGc hGF hFG hFo (fun _ => rfl) hfs hfi
      hfo K hK hx⟩

/-- A bilinear map with values in `Q` that vanishes with either argument in given submodules
descends to the quotients. -/
lemma exists_bilinear_mkQ {M M' Q : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] [AddCommGroup Q] [Module R Q] (N : Submodule R M) (N' : Submodule R M')
    (B : M →ₗ[R] M' →ₗ[R] Q) (h : ∀ X ∈ N, B X = 0) (h' : ∀ Y ∈ N', B.flip Y = 0) :
    ∃ J : (M ⧸ N) →ₗ[R] (M' ⧸ N') →ₗ[R] Q, ∀ X Y, J (N.mkQ X) (N'.mkQ Y) = B X Y := by
  refine ⟨(N'.liftQ (N.liftQ B fun X hX => LinearMap.mem_ker.2 (h X hX)).flip
    fun Y hY => LinearMap.mem_ker.2 (Submodule.linearMap_qext _ ?_)).flip, fun X Y => rfl⟩
  exact LinearMap.ext fun X => LinearMap.congr_fun (h' Y hY) X

variable {g g' G : ℕ} {f : standardHandlebodyUnion [g] → standardHandlebodyUnion [G]}
  {f' : standardHandlebodyUnion [g'] → standardHandlebodyUnion [G]}
  (hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
  (hfo : IsOrientationPreserving (standardHandlebodyOrientation [g])
    (standardHandlebodyOrientation [G]) f)
  (hfs' : ContMDiff (𝓡 3) (𝓡 3) ∞ f') (hfi' : Injective f')
  (hfo' : IsOrientationPreserving (standardHandlebodyOrientation [g'])
    (standardHandlebodyOrientation [G]) f')
  (hd : Disjoint (range f) (range f'))

/-- The union under two embeddings that carry the radicals into the radical descends to a bilinear
map of the state spaces. -/
theorem exists_bilinear_of_union
    (h : ∀ (K : FramedLink (𝓡 3) (standardHandlebodyUnion [G])) (hK : Disjoint K.image (range f))
        (x : SkeinModule (standardHandlebodyOrientation [g]) R A),
        x ∈ pairingRadical R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g]) →
        SkeinModule.unionMap R A hfs hfi hfo K hK x ∈ pairingRadical R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [G]))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [G]))
    (h' : ∀ (K : FramedLink (𝓡 3) (standardHandlebodyUnion [G]))
        (hK : Disjoint K.image (range f'))
        (x : SkeinModule (standardHandlebodyOrientation [g']) R A),
        x ∈ pairingRadical R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g']))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g']) →
        SkeinModule.unionMap R A hfs' hfi' hfo' K hK x ∈ pairingRadical R A
          (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [G]))
          Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [G])) :
    ∃ J : bhmvStateSpace R A [g] →ₗ[R] bhmvStateSpace R A [g'] →ₗ[R] bhmvStateSpace R A [G],
      ∀ X Y, J (Submodule.mkQ _ X) (Submodule.mkQ _ Y) = Submodule.mkQ _
        (SkeinModule.union₂ R A hfs hfi hfo hfs' hfi' hfo' hd X Y) := by
  have hl : ∀ (L₂ : FramedLink (𝓡 3) (standardHandlebodyUnion [g'])) X,
      SkeinModule.union₂ R A hfs hfi hfo hfs' hfi' hfo' hd X (SkeinModule.mk _ R A L₂) =
        SkeinModule.unionMap R A hfs hfi hfo (L₂.map hfs' hfi' hfo'.injective_mfderiv)
          (hd.symm.mono_left (by rw [FramedLink.image_map]; exact image_subset_range _ _)) X :=
    fun L₂ X => LinearMap.congr_fun (f := (SkeinModule.union₂ R A hfs hfi hfo hfs' hfi' hfo'
      hd).flip (SkeinModule.mk _ R A L₂)) (SkeinModule.hom_ext fun L => by
        rw [LinearMap.flip_apply, SkeinModule.union₂_mk, SkeinModule.unionMap_mk]) X
  have hr : ∀ (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) Y,
      SkeinModule.union₂ R A hfs hfi hfo hfs' hfi' hfo' hd (SkeinModule.mk _ R A L) Y =
        SkeinModule.unionMap R A hfs' hfi' hfo' (L.map hfs hfi hfo.injective_mfderiv)
          (hd.mono_left (by rw [FramedLink.image_map]; exact image_subset_range _ _)) Y :=
    fun L Y => LinearMap.congr_fun (SkeinModule.hom_ext fun L₂ => by
      rw [SkeinModule.union₂_mk, SkeinModule.unionMap_comm hfs hfi hfo hfs' hfi' hfo' hd,
        SkeinModule.unionMap_mk]) Y
  set N := pairingRadical R A
    (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [G]))
    Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [G])
  refine exists_bilinear_mkQ _ _
    ((SkeinModule.union₂ R A hfs hfi hfo hfs' hfi' hfo' hd).compr₂ N.mkQ)
    (fun X hX => SkeinModule.hom_ext fun L₂ => ?_) fun Y hY =>
      SkeinModule.hom_ext fun L => ?_
  · rw [LinearMap.compr₂_apply, LinearMap.zero_apply, hl, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact h _ _ X hX
  · rw [LinearMap.flip_apply, LinearMap.compr₂_apply, LinearMap.zero_apply, hr,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h' _ _ Y hY

lemma append_pow {n m : ℕ} {M : Type*} [Monoid M] (x : M) (i : Fin n → ℕ) (j : Fin m → ℕ) :
    (fun c => x ^ Fin.append i j c) = Fin.append (fun c => x ^ i c) fun c => x ^ j c :=
  funext fun c => by induction c using Fin.addCases <;> simp

/-- A union of two pieces coloured by powers of `v` lies in the span. -/
lemma threadEach_union_mem_vLattice (O : Subring ℂ) (A : ℂˣ) {g : ℕ}
    (M M' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (hd : Disjoint M.image M'.image)
    (i : Fin M.numComponents → ℕ) (j : Fin M'.numComponents → ℕ) :
    (Submodule.mkQ _ (SkeinModule.threadEach (standardHandlebodyOrientation [g]) A (M.union M' hd)
      (Fin.append (fun c => vColour A ^ i c) fun c => vColour A ^ j c)) :
        bhmvStateSpace ℂ A [g]) ∈ vLattice O A g := by
  rw [← append_pow]
  exact threadEach_mem_vLattice O A (M.union M' hd) (Fin.append i j)

/-- The union of two links coloured by powers of `v` under embeddings lies in the span. -/
lemma union₂_threadEach_mem_vLattice (O : Subring ℂ) (A : ℂˣ) {g : ℕ} {l l' : List ℕ}
    {e : standardHandlebodyUnion l → standardHandlebodyUnion [g]}
    {e' : standardHandlebodyUnion l' → standardHandlebodyUnion [g]}
    (hes : ContMDiff (𝓡 3) (𝓡 3) ∞ e) (hei : Injective e)
    (heo : IsOrientationPreserving (standardHandlebodyOrientation l)
      (standardHandlebodyOrientation [g]) e)
    (hes' : ContMDiff (𝓡 3) (𝓡 3) ∞ e') (hei' : Injective e')
    (heo' : IsOrientationPreserving (standardHandlebodyOrientation l')
      (standardHandlebodyOrientation [g]) e')
    (he : Disjoint (range e) (range e')) (K : FramedLink (𝓡 3) (standardHandlebodyUnion l))
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion l')) (i : Fin K.numComponents → ℕ)
    (j : Fin L.numComponents → ℕ)
    (hd : Disjoint (K.map hes hei heo.injective_mfderiv).image
      (L.map hes' hei' heo'.injective_mfderiv).image) :
    (Submodule.mkQ _ (SkeinModule.union₂ ℂ A hes hei heo hes' hei' heo' he
        (SkeinModule.threadEach (standardHandlebodyOrientation l) A K fun c => vColour A ^ i c)
        (SkeinModule.threadEach (standardHandlebodyOrientation l') A L fun c =>
          vColour A ^ j c)) : bhmvStateSpace ℂ A [g]) ∈ vLattice O A g := by
  rw [← SkeinModule.threadEach_union_map K L _ _ hes hei heo hes' hei' heo' he hd]
  exact threadEach_union_mem_vLattice O A _ _ hd i j

/-- The union of two links coloured by powers of `v` lies in the span of such links. -/
theorem mkQ_union_mem_vLattice (O : Subring ℂ) (A : ℂˣ)
    {J : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g'] →ₗ[ℂ] bhmvStateSpace ℂ A [G]}
    (hJ : ∀ X Y, J (Submodule.mkQ _ X) (Submodule.mkQ _ Y) = Submodule.mkQ _
        (SkeinModule.union₂ ℂ A hfs hfi hfo hfs' hfi' hfo' hd X Y))
    {x : bhmvStateSpace ℂ A [g]} (hx : x ∈ vLattice O A g)
    {y : bhmvStateSpace ℂ A [g']} (hy : y ∈ vLattice O A g') :
    J x y ∈ vLattice O A G := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add u u' _ _ hu hu' => rw [map_add, LinearMap.add_apply]; exact add_mem hu hu'
  | smul r u _ hu =>
      rw [show (r • u : bhmvStateSpace ℂ A [g]) = (r : ℂ) • u from rfl, map_smul,
        LinearMap.smul_apply]
      exact Submodule.smul_mem _ r hu
  | mem u hu =>
  obtain ⟨K, i, rfl⟩ := hu
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'
  | smul r v _ hv =>
      rw [show (r • v : bhmvStateSpace ℂ A [g']) = (r : ℂ) • v from rfl, map_smul]
      exact Submodule.smul_mem _ r hv
  | mem v hv =>
  obtain ⟨L, j, rfl⟩ := hv
  have hd' : Disjoint (K.map hfs hfi hfo.injective_mfderiv).image
      (L.map hfs' hfi' hfo'.injective_mfderiv).image := by
    rw [FramedLink.image_map, FramedLink.image_map]
    exact hd.mono (image_subset_range _ _) (image_subset_range _ _)
  rw [hJ]
  exact union₂_threadEach_mem_vLattice O A hfs hfi hfo hfs' hfi' hfo' hd K L i j hd'

end Canon.BHMVPlanar

end
