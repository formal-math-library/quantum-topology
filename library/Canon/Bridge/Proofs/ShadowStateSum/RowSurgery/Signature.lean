import Canon.Bridge.Proofs.ShadowStateSum.RowBlocks
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingForm
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignatureReduction
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ChainMail.BundleForm
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The linking form of the used word of a row

The linking form of a framed link with a numbered diagram is the form of the crossings of the
diagram. In the word of a row the meridian of a pair pairs its coordinate with the flux through
the pair, so it disappears with that flux: the link of a row in the framings of its data has the
signature of these framings and the crossings of the blocks on the coordinates without flux.

## Main results

* `Canon.SlicedTangle.IsNumberedDiagram.realForm_linkingMatrix`
* `Canon.SpatialFramedLink.realForm_linkingMatrix_of_framings`
* `Canon.ShadowRow.RowData.sigmaPos_sub_sigmaNeg_usedWord`
-/

noncomputable section

namespace Canon

open SlicedTangle

namespace SlicedTangle

universe u v

variable {κ : Type u} {κ' : Type v}

theorem flux_map (f : κ → κ') (z : κ' → ℝ) (s : List (TangleEnd κ)) :
    flux z (s.map (Prod.map f _root_.id)) = flux (z ∘ f) s := by
  simp [flux, Function.comp_def]

theorem flux_dualEnds (z : κ → ℝ) : ∀ s : List (TangleEnd κ), flux z (dualEnds s) = -flux z s
  | [] => by simp [dualEnds]
  | (a, d) :: s => by
    have h := flux_dualEnds z s
    simp only [dualEnds] at h ⊢
    cases d <;> simp [h, TangleEnd.flip]

theorem wordForm_colourStrands (f : κ → κ') (z : κ' → ℝ) :
    ∀ w : List (Slice κ (NoCoupon κ)),
      wordForm z (w.map (Slice.colourStrands (Coupon := NoCoupon κ') f)) = wordForm (z ∘ f) w
  | [] => rfl
  | ⟨l, g, r⟩ :: w => by
    rw [List.map_cons, wordForm_cons, wordForm_cons, wordForm_colourStrands f z w]
    cases g with
    | coupon box => exact nomatch box
    | _ => simp [Slice.crossingForm, Slice.colourStrands, Generator.colourStrands]

theorem wordForm_capsWord (z : κ → ℝ) : ∀ s : List (TangleEnd κ),
    wordForm z (capsWord s : List (Slice κ (NoCoupon κ))) = 0
  | [] => rfl
  | a :: s => by simp [capsWord, wordForm_capsWord z s, Slice.crossingForm]

/-- The flux through a bundle is linear in the coordinates. -/
def fluxLinear (s : List (TangleEnd κ)) : (κ → ℝ) →ₗ[ℝ] ℝ where
  toFun z := flux z s
  map_add' y z := by
    induction s with
    | nil => simp
    | cons a s ih => simp only [flux_cons, ih, Pi.add_apply]; ring
  map_smul' c z := by
    induction s with
    | nil => simp
    | cons a s ih =>
      simp only [flux_cons, ih, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **The linking form of a numbered diagram** is the form of its crossings. -/
theorem IsNumberedDiagram.realForm_linkingMatrix {F : SpatialFramedLink}
    {d : SlicedTangle (Fin F.numComponents) (NoCoupon (Fin F.numComponents)) [] []}
    (h : d.IsNumberedDiagram) (x : Fin F.numComponents → ℝ) :
    IntegralForm.realForm F.linkingMatrix x = wordForm x d.slices := by
  classical
  obtain ⟨L, hL, strand, e, hP, hiso, hlab, -⟩ := h
  let V := hP.visits hL
  obtain ⟨κ₀, hκ⟩ := V.exists_componentEquiv
  let ε := κ₀.trans e
  have hε : ∀ c b, x (ε (d.linkDiagram.componentAt (c, b))) = x (e (strand (c, b)).1) := fun c b =>
    congrArg (fun i => x (e i)) (hκ (c, b))
  have hM : ∀ i j, (d.linkDiagram.doubledLinkingMatrix i j : ℝ) = 2 * F.linkingMatrix (ε i) (ε j) :=
    fun i j => by
      exact_mod_cast (V.doubledLinkingMatrix_eq κ₀ hκ i j).trans
        (congrArg (2 * ·) (hiso.linkingMatrix_eq (κ₀ i) (κ₀ j)).symm)
  have key : IntegralForm.realForm d.linkDiagram.doubledLinkingMatrix (x ∘ ε) =
      2 * wordForm x d.slices := by
    rw [wordForm_eq_sum d x _ hlab, IntegralForm.realForm_apply, Finset.mul_sum]
    simp only [LinkDiagram.doubledLinkingMatrix, Int.cast_sum, Int.cast_mul, Int.cast_add,
      Finset.mul_sum, Finset.sum_mul, Function.comp_apply]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [mul_add, add_mul, Finset.sum_add_distrib, ite_and, Int.cast_ite,
      Int.cast_one, Int.cast_zero, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hε c true, hε c false]
    ring
  have hreindex : IntegralForm.realForm d.linkDiagram.doubledLinkingMatrix (x ∘ ε) =
      2 * IntegralForm.realForm F.linkingMatrix x := by
    rw [IntegralForm.realForm_apply, IntegralForm.realForm_apply, Finset.mul_sum, ← ε.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← ε.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, hM]
    ring
  linarith

end SlicedTangle

namespace SpatialFramedLink

/-- A change of the framings adds the changes on the diagonal of the linking form. -/
theorem realForm_linkingMatrix_of_framings {M : Link}
    {φ₀ φ₁ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {h₀ : ∀ i, IsFraming (M.curve i) (φ₀ i)} {h₁ : ∀ i, IsFraming (M.curve i) (φ₁ i)}
    (x : Fin M.numComponents → ℝ) :
    IntegralForm.realForm (⟨M, φ₁, h₁⟩ : SpatialFramedLink).linkingMatrix x =
      IntegralForm.realForm (⟨M, φ₀, h₀⟩ : SpatialFramedLink).linkingMatrix x +
        ∑ i, (((⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber i -
          (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber i : ℤ) : ℝ) * x i ^ 2 := by
  rw [IntegralForm.realForm_apply, IntegralForm.realForm_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h]
  · simp [linkingMatrix]
    ring
  · simp [linkingMatrix, hj.symm]

end SpatialFramedLink

namespace ShadowRow

open ChainMail (sortBundles)

section Word

universe u v z t

variable {κ : Type u} {σ : Type z} {ν : Type t} (ends : σ → List (TangleEnd κ))

theorem flux_sideEnds_eq_zero {x : κ → ℝ} (h : ∀ c, flux x (ends c) = 0) :
    ∀ p : σ × Bool, flux x (sideEnds ends p) = 0
  | (c, true) => h c
  | (c, false) => by simp [sideEnds, flux_dualEnds, h c]

theorem wordForm_blocks (blockSides : ν → List (σ × Bool))
    (block : ∀ w, SlicedTangle κ (NoCoupon κ) [] ((blockSides w).flatMap (sideEnds ends)))
    (x : κ → ℝ) : ∀ ws : List ν,
    wordForm x (blocks ends blockSides block ws).slices =
      (ws.map fun w => wordForm x (block w).slices).sum
  | [] => by simp [blocks]
  | w :: ws => by simp [blocks, SlicedTangle.tensor, wordForm_blocks blockSides block x ws]

/-- The closed pairs add twice the coordinates of the meridians times the fluxes. -/
theorem wordForm_caps (dc : σ → κ) (x : κ → ℝ) : ∀ cs : List σ,
    wordForm x (caps ends dc cs : SlicedTangle κ (NoCoupon κ) _ _).slices =
      (cs.map fun c => 2 * x (dc c) * flux x (ends c)).sum
  | [] => by simp [caps]
  | c :: cs => by
    simp [caps, jointCaps, nestedCaps, SlicedTangle.tensor, wordForm_caps dc x cs,
      wordForm_capsWord, ChainMail.wordForm_meridian, -List.map_map]

/-- The form of the word of a row: the blocks, the sorting and the closed pairs. -/
theorem wordForm_word [Fintype σ] [DecidableEq σ] [Fintype ν] (blockSides : ν → List (σ × Bool))
    (block : ∀ w, SlicedTangle κ (NoCoupon κ) [] ((blockSides w).flatMap (sideEnds ends)))
    (dc : σ → κ) (hperm : (blockRow blockSides).Perm (capRow σ)) (x : κ → ℝ) :
    wordForm x (word ends blockSides block dc hperm).slices =
      ∑ w, wordForm x (block w).slices +
        wordForm x (sortBundles (sideEnds ends) (blockRow blockSides) (capRow σ) hperm :
          SlicedTangle κ (NoCoupon κ) _ _).slices +
        2 * ∑ c, x (dc c) * flux x (ends c) := by
  show wordForm x ((blocks ends blockSides block _).slices ++ ((sortBundles (sideEnds ends) _ _
    hperm).slices ++ (caps ends dc _).slices)) = _
  rw [wordForm_append, wordForm_append, wordForm_blocks, wordForm_caps, Finset.sum_map_toList,
    Finset.sum_map_toList, Finset.mul_sum, add_assoc]
  simp only [mul_assoc]

end Word

namespace RowData

variable {ν σ τ : Type} [Fintype ν] [Fintype σ] [DecidableEq σ] [Fintype τ]
  (R : RowData ν σ τ)

/-- **The signature of the link of a row.** A link that the used word draws, in the framings of
the data, has the signature of the form of these framings and of the crossings of the blocks, on
the coordinates of the components without flux through the pairs. -/
theorem sigmaPos_sub_sigmaNeg_usedWord {M : Link} {ec : τ → Fin M.numComponents}
    {dc : σ → Fin M.numComponents} (hb : Function.Bijective (Sum.elim ec dc))
    {φ₀ φ₁ : Fin M.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    {h₀ : ∀ i, IsFraming (M.curve i) (φ₀ i)} {h₁ : ∀ i, IsFraming (M.curve i) (φ₁ i)}
    (hword : IsNumberedDiagram (F := ⟨M, φ₀, h₀⟩) (R.usedWord ec dc))
    (hframing : ∀ e, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (ec e) -
      (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber (ec e) = R.framing e)
    (hmeridian : ∀ c, (⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber (dc c) =
      (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber (dc c))
    {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (f : X →ₗ[ℝ] (τ → ℝ)) (hf : ∀ z, z ∈ LinearMap.range f ↔ ∀ c, flux z (R.ends c) = 0)
    (P : QuadraticForm ℝ X)
    (hP : ∀ x, P x = ∑ e, (R.framing e : ℝ) * f x e ^ 2 +
      ∑ ξ, wordForm (f x) (R.block ξ).slices) :
    ((⟨M, φ₁, h₁⟩ : SpatialFramedLink).sigmaPos : ℤ) -
      (⟨M, φ₁, h₁⟩ : SpatialFramedLink).sigmaNeg = (sigPos P : ℤ) - sigNeg P := by
  classical
  set Q := IntegralForm.realForm (⟨M, φ₁, h₁⟩ : SpatialFramedLink).linkingMatrix with hQdef
  let sort : List (Slice τ (NoCoupon τ)) := (sortBundles (sideEnds R.ends)
    (blockRow R.blockSides) (capRow σ) R.blockRow_perm_capRow).slices
  let A : (τ → ℝ) → ℝ := fun z => ∑ e, (R.framing e : ℝ) * z e ^ 2 +
    ∑ ξ, wordForm z (R.block ξ).slices + wordForm z sort
  -- the linking form in the coordinates of the components and of the meridians
  have hQ : ∀ x : Fin M.numComponents → ℝ,
      Q x = A (x ∘ ec) + 2 * ∑ c, x (dc c) * flux (x ∘ ec) (R.ends c) := by
    intro x
    have hd : ∑ i, (((⟨M, φ₁, h₁⟩ : SpatialFramedLink).framingNumber i -
        (⟨M, φ₀, h₀⟩ : SpatialFramedLink).framingNumber i : ℤ) : ℝ) * x i ^ 2 =
        ∑ e, (R.framing e : ℝ) * x (ec e) ^ 2 := by
      rw [← hb.sum_comp, Fintype.sum_sum_type]
      simp [hframing, hmeridian]
    have hblk : ∀ ξ, wordForm x (newBlock R.ends R.blockSides ec R.block ξ :
        SlicedTangle _ (NoCoupon _) _ _).slices =
          wordForm (x ∘ ec) (R.block ξ).slices := fun ξ => by
      simp [newBlock, SlicedTangle.colourStrands, wordForm_colourStrands]
    have hsort : wordForm x (sortBundles (sideEnds (newEnds R.ends ec)) (blockRow R.blockSides)
        (capRow σ) R.blockRow_perm_capRow :
          SlicedTangle _ (NoCoupon _) _ _).slices = wordForm (x ∘ ec) sort := by
      rw [← funext (map_sideEnds R.ends ec), ← ChainMail.colourStrands_sortBundles,
        wordForm_colourStrands]
    have hw : wordForm x (R.usedWord ec dc :
        SlicedTangle (Fin M.numComponents) (NoCoupon (Fin M.numComponents)) [] []).slices =
        ∑ ξ, wordForm (x ∘ ec) (R.block ξ).slices + wordForm (x ∘ ec) sort +
          2 * ∑ c, x (dc c) * flux (x ∘ ec) (R.ends c) := by
      rw [usedWord, wordForm_word, hsort, Finset.sum_congr rfl fun ξ _ => hblk ξ]
      simp only [flux_map]
    rw [hQdef, SpatialFramedLink.realForm_linkingMatrix_of_framings (φ₀ := φ₀) (h₀ := h₀), hd,
      hword.realForm_linkingMatrix]
    refine (congrArg (· + _) hw).trans ?_
    simp only [A, Function.comp_apply]
    ring
  let u : (Fin M.numComponents → ℝ) →ₗ[ℝ] (τ → ℝ) := LinearMap.funLeft ℝ ℝ ec
  have hext : ∀ z w, ∃ x, u x = z ∧ x ∘ dc = w := fun z w =>
    ⟨Function.extend (Sum.elim ec dc) (Sum.elim z w) 0,
      funext fun e => hb.1.extend_apply _ _ (.inl e),
      funext fun c => hb.1.extend_apply _ _ (.inr c)⟩
  have hA0 : A 0 = 0 := by
    have h0 := hQ 0
    simp only [map_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
      add_zero, Pi.zero_comp] at h0
    exact h0.symm
  have hI : ∀ x ∈ LinearMap.ker u, Q x = 0 := fun x hx => by
    rw [hQ, show x ∘ ec = 0 from hx, hA0]
    simp [flux]
  let S : Submodule ℝ (Fin M.numComponents → ℝ) :=
    LinearMap.ker ((LinearMap.pi fun c => fluxLinear (R.ends c)).comp u)
  have hmem : ∀ x, x ∈ S ↔ ∀ c, flux (x ∘ ec) (R.ends c) = 0 := fun x =>
    LinearMap.mem_ker.trans funext_iff
  have hS : ∀ x, x ∈ S ↔ ∀ y ∈ LinearMap.ker u, QuadraticMap.polar Q x y = 0 := by
    have hp : ∀ x, ∀ y ∈ LinearMap.ker u, QuadraticMap.polar Q x y =
        2 * ∑ c, y (dc c) * flux (x ∘ ec) (R.ends c) := fun x y hy => by
      have : (x + y) ∘ ec = x ∘ ec := funext fun e => by
        simpa using congrFun (show y ∘ ec = 0 from hy) e
      rw [QuadraticMap.polar, hI y hy, hQ, hQ, this]
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    refine fun x => ⟨fun hx y hy => ?_, fun hx => (hmem x).2 fun c => ?_⟩
    · simp [hp x y hy, (hmem x).1 hx]
    · obtain ⟨y, hy, hy'⟩ := hext 0 (Pi.single c 1)
      have h := hx y hy
      rw [hp x y hy] at h
      have h' : ∀ c', y (dc c') = Pi.single (M := fun _ : σ => ℝ) c 1 c' := congrFun hy'
      simpa [h', Pi.single_apply] using h
  let g : S →ₗ[ℝ] LinearMap.range f :=
    (u.comp S.subtype).codRestrict _ fun x => (hf _).2 ((hmem x.1).1 x.2)
  have hg : Function.Surjective g := fun z => by
    obtain ⟨x, hx, -⟩ := hext z.1 0
    exact ⟨⟨x, (hmem x).2 fun c => by
      show flux (u x) _ = 0
      rw [hx]
      exact (hf _).1 z.2 c⟩, Subtype.ext hx⟩
  obtain ⟨k, hk⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 f.surjective_rangeRestrict)
  have hk' : ∀ z, f (k z) = z.1 := fun z => congrArg Subtype.val (LinearMap.congr_fun hk z)
  have hAflux : ∀ z : τ → ℝ, (∀ c, flux z (R.ends c) = 0) → A z =
      ∑ e, (R.framing e : ℝ) * z e ^ 2 + ∑ ξ, wordForm z (R.block ξ).slices := fun z hz => by
    simp [A, sort, ChainMail.wordForm_sortBundles_eq_zero _ (flux_sideEnds_eq_zero _ hz)]
  have hP' : P = (P.comp k).comp f.rangeRestrict := by
    ext x
    rw [QuadraticMap.comp_apply, QuadraticMap.comp_apply, hP, hP, hk']
    rfl
  have hres : Q.restrict S = (P.comp k).comp g := by
    ext ⟨x, hx⟩
    show Q x = P (k _)
    rw [hP, hk', hQ, hAflux _ ((hmem x).1 hx)]
    simp [(hmem x).1 hx, g, u]
    rfl
  show (sigPos Q : ℤ) - sigNeg Q = _
  rw [← QuadraticForm.sigPos_sub_sigNeg_restrict Q _ S hI hS, hres,
    QuadraticForm.sigPos_comp_of_surjective _ g hg, QuadraticForm.sigNeg_comp_of_surjective _ g hg]
  conv_rhs => rw [hP']
  rw [QuadraticForm.sigPos_comp_of_surjective _ _ f.surjective_rangeRestrict,
    QuadraticForm.sigNeg_comp_of_surjective _ _ f.surjective_rangeRestrict]

end RowData

end ShadowRow

end Canon

end
