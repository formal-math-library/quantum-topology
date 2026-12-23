/-
Positivity of the weighted colour sums of doubled links.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleColouringSum
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.ColouredContent
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.DrawnColours
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.DrawnLink
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.Flattening

/-!
# Positivity of doubled links

For links in the half space above the cut, the weighted colour sums of the doubled links of all
pairs form a positive semidefinite matrix in a unitary ribbon fusion category with positive
dimensions: the doubled links are drawn as doubles of half diagrams.

## Main results

* `Canon.HasPositiveDimensions.re_sum_colouringSum_doubledLink_nonneg`
-/

noncomputable section

open CategoryTheory MonoidalCategory ComplexConjugate Set Function
open scoped Manifold ContDiff

namespace Canon

open SlicedTangle (NoCoupon cutPairEnds)
open Skein (RibbonPicture IsCut IsDrawing columnBox heightShift)

universe v u i

/-- The link without components. -/
private def noLink : SpatialFramedLink where
  numComponents := 0
  curve i := i.elim0
  smooth i := i.elim0
  periodic i := i.elim0
  deriv_ne_zero i := i.elim0
  eq_imp i := i.elim0
  framing i := i.elim0
  isFraming i := i.elim0

/-- The empty link is a half link. -/
private theorem isHalfLink_noLink {g : ℕ} (U : CutAxis g) : noLink.IsHalfLink U :=
  ⟨fun i => i.elim0, fun _ j => j.elim0⟩

/-- Turning a slice upside down twice gives it back. -/
private theorem slice_upsideDown_twice {κ : Type} (x : SlicedTangle.Slice κ (NoCoupon κ)) :
    x.upsideDown.upsideDown = x := by
  simp [SlicedTangle.Slice.upsideDown]

/-- Without coupons a change of colours of a slice only recolours strands. -/
private theorem slice_mapColours_eq {κ : Type} (f : κ → κ) (x : SlicedTangle.Slice κ (NoCoupon κ)) :
    (x.mapColours f (fun {_ _} box => box.elim) : SlicedTangle.Slice κ (NoCoupon κ)) =
      x.colourStrands f := by
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact box.elim
  | _ => rfl

namespace HasPositiveDimensions

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] [Finite (SimpleClass C)]

open SlicedTangle in
/-- **Positivity of doubled links.** The weighted colour sums of the doubles of links above the
cut form a positive semidefinite matrix. -/
theorem re_sum_colouringSum_doubledLink_nonneg (h : HasPositiveDimensions C) (hU : IsUnitary C)
    {g : ℕ} {U : CutAxis g} {ι : Type i} (S : Finset ι) (z : ι → ℂ) (L : ι → SpatialFramedLink)
    (hL : ∀ p, (L p).IsHalfLink U) (m : ι → ι → ℕ)
    (d : ∀ p q, SlicedTangle (Fin (m p q)) (NoCoupon (Fin (m p q))) [] [])
    (hd : ∀ p q, (d p q).IsComponentLabelled)
    (hrep : ∀ p q, (d p q).linkDiagram.RepresentsFramed (doubledLink (hL p) (hL q))) :
    0 ≤ (∑ p ∈ S, ∑ q ∈ S, z p * conj (z q) * colouringSum ℂ C (d p q) (hd p q)).re := by
  classical
  let n : {p // p ∈ S} → ℕ := fun p => (L p).numComponents
  -- lay the finite family flat
  set T : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ p : {p // p ∈ S}, (L p).toLink.image ∪ cutReflection '' (L p).toLink.image
  have hTc : IsCompact T := isCompact_iUnion fun p =>
    (L p).toLink.isCompact_image.union
      ((L p).toLink.isCompact_image.image contMDiff_cutReflection.continuous)
  have hT0 : ∀ w ∈ T, w 1 ≠ 0 := by
    intro w hw
    obtain ⟨p, hw | ⟨w', hw', rfl⟩⟩ := mem_iUnion.1 hw
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw
      exact ((hL p).pos i t).ne'
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hw'
      have := (hL p).pos i t
      simp [cutReflection]
      linarith
  have hmem : ∀ (p : {p // p ∈ S}) i t, (L p).curve i t ∈ T := fun p i t =>
    mem_iUnion.2 ⟨p, .inl (mem_iUnion.2 ⟨i, t, rfl⟩)⟩
  have hmem' : ∀ (p : {p // p ∈ S}) i t, cutReflection ((L p).curve i t) ∈ T := fun p i t =>
    mem_iUnion.2 ⟨p, .inr ⟨_, mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩⟩
  obtain ⟨Φ, hsm, hinj, himm, h0, hcomm, hpos, hbd, hfar, hrow⟩ := exists_cutFlattening U hTc hT0
  have hψ : IsCutMap U T (Φ 1) :=
    ⟨hsm.comp (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id), hinj 1, himm 1, hcomm, hpos,
      hbd, hfar⟩
  obtain ⟨x, -, hrow⟩ := hrow (Sum.inl : Fin g → Fin g ⊕ Bool × ℕ)
  let s := cutPairEnds (List.ofFn (Sum.inl : Fin g → Fin g ⊕ Bool × ℕ))
  let G := fun p q : {p // p ∈ S} => hψ.flatGraph (hL p) (hL q)
  have hcut : ∀ p q, IsCut (G p q) s x (-1) 1 := fun p q =>
    hψ.isCut_flatGraph _ _ (hmem p) (hmem' q) hrow
  have hcontent : ∀ p q, (RibbonPicture.ofGraph (G p q).1).restrict (columnBox (1 / 2) (5 / 2)) =
      (RibbonPicture.ofGraph (G p p).1).restrict (columnBox (1 / 2) (5 / 2)) := fun p q =>
    hψ.restrict_upper_eq _ _ (hmem p) (hmem' q) _ (hmem' p)
  obtain ⟨D, hhalf, hdouble⟩ := Skein.exists_double_drawing (s := s) (x := x)
    (fun p => (RibbonPicture.ofGraph (G p p).1).restrict (columnBox (1 / 2) (5 / 2)))
    fun p => ⟨G p p, ⟨(hcut p p).row.mono (by norm_num) le_rfl, (hcut p p).mem⟩, rfl⟩
  -- the colours of a half diagram
  let e : ∀ p, Fin (g + n p) → Fin g ⊕ Bool × ℕ := fun p =>
    Fin.append Sum.inl fun j => Sum.inr (true, (j : ℕ))
  have he : ∀ p, Function.Injective (e p) := fun p => Fin.append_injective_iff.2
    ⟨Sum.inl_injective, fun i j h => Fin.ext (congrArg Prod.snd (Sum.inr_injective h)),
      fun i j h => nomatch h⟩
  have hmapEnds : ∀ p, (cutPairEnds ((List.ofFn _root_.id).map (Fin.castAdd (n p)))).map
      (Prod.map (e p) _root_.id) = s := fun p => by
    simp [s, map_pairEnds, List.map_ofFn, Function.comp_def, e]
  have hr0 : ∀ p (k : Fin (g + (n p + 0))), doubledColour g (n p) 0 k ∈ range (e p) := fun p k => by
    induction k using Fin.addCases with
    | left k => exact ⟨Fin.castAdd _ k, by simp [e, doubledColour]⟩
    | right k =>
      induction k using Fin.addCases with
      | left k =>
        refine ⟨Fin.natAdd _ k, ?_⟩
        rw [doubledColour, Fin.append_right, Fin.append_left]
        simp [e]
      | right k => exact k.elim0
  have hcolour : ∀ p, ∀ y ∈ (D p).slices, ∀ a ∈ y.src ++ y.tgt, a.1 ∈ range (e p) := by
    intro p y hy a ha
    let G₀ := hψ.flatGraph (hL p) (isHalfLink_noLink U)
    have hcut₀ : IsCut G₀ s x (-1) 1 :=
      hψ.isCut_flatGraph _ _ (hmem p) (fun i => i.elim0) hrow
    obtain ⟨G', hiso, hdraw⟩ := hhalf G₀ p ⟨hcut₀.row.mono (by norm_num) le_rfl, hcut₀.mem⟩
      (hψ.restrict_upper_eq _ _ (hmem p) (fun i => i.elim0) _ (hmem' p))
    obtain ⟨_, ⟨r, ⟨hr, -⟩, rfl⟩, hra⟩ := hdraw.2.1.exists_colour_eq y hy a ha
    obtain ⟨-, τ, hτ, -⟩ := Skein.exists_isIsotopicVia_loopLink hiso
    obtain ⟨j | j, t, -, c, -, rfl⟩ := hr
    · have hc : a.1 = doubledColour g (n p) 0 (τ.symm j) := by
        rw [← hra]
        show G'.1.loopColour j = _
        conv_lhs => rw [← τ.apply_symm_apply j, hτ]
        rfl
      rw [hc]
      exact hr0 p _
    · exact (Fin.cast G'.numEdges_eq_zero j).elim0
  choose X hX using fun p => (existsUnique_colourStrands_eq (he p) (s₀ := [])
    (t₀ := cutPairEnds ((List.ofFn _root_.id).map (Fin.castAdd (n p))))
    ((D p).upsideDown.copy rfl (hmapEnds p).symm) fun y hy a ha => by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      rw [Slice.src_upsideDown, Slice.tgt_upsideDown] at ha
      exact hcolour p y' (List.mem_reverse.1 hy') a (List.mem_append.2 (List.mem_append.1 ha).symm))
    |>.exists
  have hXs : ∀ p, (X p).slices.map (Slice.colourStrands (e p)) =
      (D p).slices.reverse.map Slice.upsideDown := fun p => congrArg SlicedTangle.slices (hX p)
  -- the doubles are drawn by the graphs
  let σ : ∀ p q, Fin (g + (n q + n p)) ≃ Fin (g + (n p + n q)) := fun p q =>
    finSumFinEquiv.symm.trans (((Equiv.refl _).sumCongr finAddFlip).trans finSumFinEquiv)
  have hσ : ∀ p q, doubledColour g (n p) (n q) ∘ σ p q =
      Fin.append Sum.inl (Fin.append (fun j => Sum.inr (false, (j : ℕ)))
        fun j => Sum.inr (true, (j : ℕ))) := fun p q => by
    funext k
    induction k using Fin.addCases with
    | left k => simp [σ, doubledColour]
    | right k => induction k using Fin.addCases <;> simp [σ, doubledColour, finAddFlip]
  have hf : s.map (Prod.map (doubledFlip g) _root_.id) = s := by
    simp [s, map_pairEnds, List.map_ofFn, Function.comp_def, doubledFlip]
  have key : ∀ p q : {p // p ∈ S}, ∃ K, ((doubledLink (hL p) (hL q)).toFramedLink.toRibbonGraph
        (doubledColour g (n p) (n q))).IsIsotopic K ∧
      IsDrawing (RibbonPicture.ofGraph K.1) ((double (List.ofFn _root_.id) (X q)
        (X p)).colourStrands
        (doubledColour g (n p) (n q) ∘ σ p q) : SlicedTangle _ (NoCoupon _) [] []) := by
    intro p q
    obtain ⟨hpic, hiso⟩ := hψ.ofGraph_mirrored_substitute (hL p) (hL q)
    obtain ⟨K, hK, hdrawn⟩ := hdouble (G q p) p q (doubledFlip g) hf (hcut q p) (hcontent q p)
      (by rw [hpic]; exact hcontent p q)
    refine ⟨K, (ClosedEmbeddedRibbonGraph.isIsotopic_map _ hsm hinj himm h0).trans _ _ _
      (hiso.trans _ _ _ hK), ?_⟩
    obtain ⟨h1, h2, h3⟩ := hdrawn
    refine ⟨h1, ?_, h3⟩
    rw [hσ, colourStrands_double]
    have hflip : (Fin.append Sum.inl fun j => Sum.inr (false, (j : ℕ))) = doubledFlip g ∘ e q := by
      funext k
      induction k using Fin.addCases <;> simp [e, doubledFlip]
    have hlow : (colourHalf (List.ofFn _root_.id) (X q) Sum.inl
        fun j => Sum.inr (false, (j : ℕ))).slices = ((D q).mapColours (doubledFlip g)
          fun {_ _} box => box.elim : SlicedTangle _ (NoCoupon _) _ _).upsideDown.slices := by
      show (X q).slices.map (Slice.colourStrands (Fin.append Sum.inl _)) =
        (((D q).slices.map _).reverse.map Slice.upsideDown)
      rw [hflip]
      refine ((List.map_congr_left fun y _ =>
        (Slice.colourStrands_comp (e q) (doubledFlip g) y).symm).trans
          (List.map_map (f := Slice.colourStrands (e q))
            (g := Slice.colourStrands (doubledFlip g))).symm).trans
              ((congrArg (List.map _) (hXs q)).trans ?_)
      simp only [List.map_reverse, List.map_map]
      refine congrArg List.reverse (List.map_congr_left fun y _ => ?_)
      simp [slice_mapColours_eq, Slice.colourStrands_upsideDown]
    have hup : (colourHalf (List.ofFn _root_.id) (X p) Sum.inl
        fun j => Sum.inr (true, (j : ℕ))).upsideDown.slices = (D p).slices := by
      show ((X p).slices.map (Slice.colourStrands (e p))).reverse.map Slice.upsideDown = _
      rw [hXs, List.map_reverse, List.map_map, List.map_reverse, List.reverse_reverse]
      exact (List.map_congr_left fun y _ => slice_upsideDown_twice y).trans (List.map_id _)
    show Skein.IsWordPicture _ (_ ++ _) _ _ _
    rw [hlow, hup]
    exact h2
  choose K hK hKd using key
  have hlab : ∀ p q, (double (List.ofFn _root_.id) (X q) (X p)).IsComponentLabelled := fun p q =>
    isComponentLabelled_of_isIsotopic_of_isDrawing (injective_doubledColour _ _ _) (hK p q)
      (hKd p q)
  have hval : ∀ p q : {p // p ∈ S}, colouringSum ℂ C (double (List.ofFn _root_.id) (X q) (X p))
      (hlab p q) = colouringSum ℂ C (d p q) (hd p q) := fun p q =>
    colouringSum_eq_of_isIsotopic_of_isDrawing ℂ C (hd p q) (hrep p q)
      (injective_doubledColour _ _ _) (hK p q) (hKd p q) _
  have hnn := h.re_sum_colouringSum_double_nonneg hU (List.ofFn _root_.id) Finset.univ
    (fun p : {p // p ∈ S} => conj (z p)) n X fun p q => hlab q p
  refine hnn.trans (le_of_eq (congrArg Complex.re ?_))
  rw [Finset.sum_comm, Finset.univ_eq_attach,
    ← S.sum_attach fun p => ∑ q ∈ S, z p * conj (z q) * colouringSum ℂ C (d p q) (hd p q)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← S.sum_attach fun q => z p * conj (z q) * colouringSum ℂ C (d p q) (hd p q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← hval, Complex.conj_conj, mul_comm (conj (z q.1))]

end HasPositiveDimensions

end Canon

end
