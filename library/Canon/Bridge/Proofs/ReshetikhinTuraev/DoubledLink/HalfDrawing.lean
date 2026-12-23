/-
Half diagrams of graphs cut by a plane.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubledLink.MirroredGraph
import Canon.Other.Proofs.Lemmas.Knot.Tangle.UpsideDown
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.HeightChange
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SplitDrawing

/-!
# Half diagrams of graphs cut by a plane

A graph in a column is cut by the plane `y = 0` when it meets a slab round the plane only in a
straight row.  Its content above the plane has one half diagram, whatever lies below: the graph
moves, above only, to draw it.  When the content below is the reflected content of another cut
graph, reflecting and moving again gives a drawing of the double of the two half diagrams.

## Main definitions

* `Canon.Skein.IsCut`: a graph in a column cut by the plane.

## Main results

* `Canon.Skein.exists_half_diagram`, `Canon.Skein.exists_double_drawing`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein

open RibbonExamples (Space)
open SlicedTangle (NoCoupon)

universe u v

variable {κ : Type u}

/-- The closed graphs without coupons in space. -/
private abbrev Graph (κ : Type u) : Type _ :=
  ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) (EuclideanSpace ℝ (Fin 3))

private abbrev pic (G : Graph κ) : SpacePicture κ (NoCoupon κ) := RibbonPicture.ofGraph G.1

/-- The graph lies in the column over the square between the heights `±5/2` and between the
heights `a` and `b` it is a straight row. -/
structure IsCut (G : ClosedEmbeddedRibbonGraph κ (NoCoupon κ) (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (s : List (TangleEnd κ)) (x : Fin s.length → ℝ) (a b : ℝ) : Prop where
  row : IsStraightRow (RibbonPicture.ofGraph G.1) s x a b
  mem : ∀ z ∈ (RibbonPicture.ofGraph G.1).points, |z 0| < 1 ∧ |z 1| < 5 / 2 ∧ |z 2| < 1

variable {s : List (TangleEnd κ)} {x : Fin s.length → ℝ}

/-- A graph is isotopic to its translates along the axis of the column. -/
theorem exists_isIsotopic_heightShift {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (h : ℝ) :
    ∃ H : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)), G.IsIsotopic H ∧
      RibbonPicture.ofGraph H.1 = (RibbonPicture.ofGraph G.1).map (heightShift h) := by
  obtain ⟨H, hiso, hH⟩ := exists_isIsotopic_heightChange G (g := fun y => y + h) (by fun_prop)
    fun y => by simp
  have e : heightShift h = heightChange fun y => y + h := funext fun z => PiLp.ext fun i => by
    fin_cases i <;> simp [heightChange, heightShift]
  exact ⟨H, hiso, by rw [e]; exact hH⟩

/-- A shift of heights adds to the second coordinate. -/
private lemma heightShift_apply_one (h : ℝ) (z : Space) : heightShift h z 1 = z 1 + h := by
  simp [heightShift]

/-- The raised box lies above the plane in the open column. -/
private lemma mem_openUpper {z : Space} (hz : z ∈ heightShift (3 / 2) '' modelBox) :
    |z 0| < 1 ∧ (1 / 2 < z 1 ∧ z 1 < 5 / 2) ∧ |z 2| < 1 := by
  obtain ⟨w, hw, rfl⟩ := hz
  have h1 := abs_lt.1 (hw 1)
  refine ⟨by simpa [heightShift] using hw 0, ?_, by simpa [heightShift] using hw 2⟩
  rw [heightShift_apply_one]
  constructor <;> linarith

/-- **The half diagram of the content above the plane.** The cut graphs with the content `P` above
are isotopic to graphs, the same off the open box above, that draw one diagram there. -/
theorem exists_half_diagram (P : SpacePicture κ (NoCoupon κ))
    (hP : ∃ G : Graph κ, IsCut G s x (1 / 2) 1 ∧
      (RibbonPicture.ofGraph G.1).restrict (columnBox (1 / 2) (5 / 2)) = P) :
    ∃ d : SlicedTangle κ (NoCoupon κ) s [], ∀ G : Graph κ, IsCut G s x (1 / 2) 1 →
      (RibbonPicture.ofGraph G.1).restrict (columnBox (1 / 2) (5 / 2)) = P →
      ∃ G' : Graph κ, G.IsIsotopic G' ∧
        (∀ z ∈ (RibbonPicture.ofGraph G'.1).points, |z 0| < 1 ∧ |z 1| < 5 / 2 ∧ |z 2| < 1) ∧
        (∀ U, Disjoint U (heightShift (3 / 2) '' modelBox) →
          (RibbonPicture.ofGraph G'.1).restrict U = (RibbonPicture.ofGraph G.1).restrict U) ∧
        IsDrawing (((RibbonPicture.ofGraph G'.1).restrict (columnBox (1 / 2) (5 / 2))).map
          (heightShift (-(3 / 2)))) d := by
  let ι := {G : Graph κ // IsCut G s x (1 / 2) 1 ∧
    (RibbonPicture.ofGraph G.1).restrict (columnBox (1 / 2) (5 / 2)) = P}
  have : Nonempty ι := let ⟨G, hG⟩ := hP; ⟨⟨G, hG⟩⟩
  choose T hTiso hT using fun G : ι => exists_isIsotopic_heightShift G.1 (-(3 / 2))
  have hcube : ∀ G : ι, (pic (T G)).restrict (columnBox (-1) 1) = P.map (heightShift (-(3 / 2))) :=
    fun G => by
      rw [show pic (T G) = _ from hT G, RibbonPicture.restrict_map, heightShift_preimage_columnBox]
      norm_num
      exact congrArg _ G.2.2
  obtain ⟨d, hd⟩ := exists_lower_drawing (t := s) (x := x) T (η := 1 / 2) (by norm_num)
    (fun i j => (hcube i).trans (hcube j).symm)
    (fun i => by
      have h := i.2.1.row.map_heightShift (-(3 / 2))
      rw [show RibbonPicture.ofGraph (T i).1 = _ from hT i]
      convert h using 1 <;> norm_num)
    fun i z hz hm => by
      rw [show RibbonPicture.ofGraph (T i).1 = _ from hT i, RibbonPicture.points_map] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨h0, h1, h2⟩ := i.2.1.mem w hw
      refine ⟨by simpa [heightShift] using h0, by simpa [heightShift] using h2, ?_⟩
      rw [heightShift_apply_one]
      linarith [(abs_lt.1 h1).2]
  refine ⟨d, fun G hG hGP => ?_⟩
  obtain ⟨T', hiso, hoff, hdraw⟩ := hd ⟨G, hG, hGP⟩
  obtain ⟨G', hG'iso, hG'⟩ := exists_isIsotopic_heightShift T' (3 / 2)
  have hoff' : ∀ U, Disjoint U (heightShift (3 / 2) '' modelBox) →
      (pic G').restrict U = (pic G).restrict U := fun U hU => by
    have hdis : Disjoint (heightShift (3 / 2) ⁻¹' U) (heightShift 0 '' modelBox) := by
      refine disjoint_left.2 ?_
      rintro _ hz ⟨w, hw, rfl⟩
      refine disjoint_left.1 hU hz ⟨w, hw, ?_⟩
      ext k
      fin_cases k <;> simp [heightShift]
    rw [show pic G' = _ from hG', RibbonPicture.restrict_map, hoff _ hdis, hT,
      RibbonPicture.restrict_map, ← preimage_comp]
    have he : heightShift (3 / 2) ∘ heightShift (-(3 / 2)) = id := funext fun z => by
      ext k; fin_cases k <;> simp [heightShift]
    rw [he, preimage_id]
    have h := map_heightShift_heightShift ((pic G).restrict U) (-(3 / 2))
    rwa [neg_neg] at h
  refine ⟨G', (hTiso ⟨G, hG, hGP⟩).trans _ _ _ (hiso.trans _ _ _ hG'iso), fun z hz => ?_, hoff', ?_⟩
  · rcases mem_or_mem_of_restrict_eq hoff' hz with h | h
    · exact hG.mem z h
    · obtain ⟨h0, ⟨h1, h1'⟩, h2⟩ := mem_openUpper h
      exact ⟨h0, abs_lt.2 ⟨by linarith, h1'⟩, h2⟩
  · rw [show (RibbonPicture.ofGraph G'.1) = _ from hG', RibbonPicture.restrict_map,
      heightShift_preimage_columnBox, map_heightShift_heightShift]
    norm_num
    rwa [closedBox_eq_columnBox] at hdraw

/-- The reflection exchanges the columns above and below the plane. -/
theorem cutReflection_preimage_columnBox (a b : ℝ) :
    cutReflection ⁻¹' columnBox a b = columnBox (-b) (-a) := by
  ext z
  simp [cutReflection, columnBox, le_neg, neg_le, and_comm]

/-- A straight row stays one under the reflection. -/
theorem IsStraightRow.mirrored {P : SpacePicture κ (NoCoupon κ)} {a b : ℝ}
    (h : IsStraightRow P s x a b) : IsStraightRow P.mirrored s x (-b) (-a) := by
  have hco : ∀ (i : Fin 3) (w : TangentBundle (𝓡 3) Space),
      coord i (tangentMap (𝓡 3) (𝓡 3) cutReflection w) =
        (![1, -1, 1] : Fin 3 → ℝ) i * coord i w := fun i w => by
    rw [cutReflection_eq_axisAffine]
    exact (congrArg (coord i) (tangentMap_axisAffine _ 0 w.proj w.2)).trans
      (axisScale_apply _ w.2 i)
  refine ⟨h.strictMono, h.abs_lt, eq_empty_of_forall_notMem fun c _ => c.2.box.elim,
    fun j y hy => ?_, ?_⟩
  · rw [RibbonPicture.ribbonSet_mirrored]
    refine ⟨_, h.covered j (-y) ⟨le_neg.1 hy.2, neg_le.1 hy.1⟩, ?_⟩
    ext k
    fin_cases k <;> simp [cutReflection]
  · rintro _ ⟨d, hd, rfl⟩ hm
    change cutReflection d.framed.proj ∈ columnBox _ _ at hm
    rw [← mem_preimage, cutReflection_preimage_columnBox, neg_neg, neg_neg] at hm
    obtain ⟨j, h0, h2, ⟨hl0, hl⟩, ⟨hc, hs⟩, hd0, hd2⟩ := h.straight d hd hm
    refine ⟨j, ?_, ?_, ⟨?_, ?_⟩, ⟨hc, ?_⟩, ?_, ?_⟩
    · show cutReflection d.framed.proj 0 = _
      simpa [cutReflection] using h0
    · show cutReflection d.framed.proj 2 = _
      simpa [cutReflection] using h2
    · exact (hco _ _).trans (by rw [hl0, mul_zero])
    · simp only [RibbonPoint.framed, RibbonPoint.direction, coord_neg, hco] at hl ⊢
      simp
      nlinarith
    · simp only [RibbonPoint.direction, coord_neg, hco]
      simp only [RibbonPoint.direction] at hs
      simpa using hs
    · simp only [RibbonPoint.direction, coord_neg, hco]
      simp only [RibbonPoint.direction] at hd0
      simp [hd0]
    · simp only [RibbonPoint.direction, coord_neg, hco]
      simp only [RibbonPoint.direction] at hd2
      simp [hd2]

/-- The reflection carries a translation to the opposite one. -/
theorem RibbonPicture.mirrored_map_heightShift (P : SpacePicture κ (NoCoupon κ)) (h : ℝ) :
    (P.map (heightShift h) : SpacePicture κ (NoCoupon κ)).mirrored =
      P.mirrored.map (heightShift (-h)) := by
  have hd : ∀ h : ℝ, MDifferentiable (𝓡 3) (𝓡 3) (heightShift h) := fun h =>
    (contDiff_axisAffine _ _).contMDiff.mdifferentiable (by simp)
  have hR : MDifferentiable (𝓡 3) (𝓡 3) cutReflection :=
    contMDiff_cutReflection.mdifferentiable (by simp)
  have hcomp : cutReflection ∘ heightShift h = heightShift (-h) ∘ cutReflection :=
    funext fun z => by
      ext k
      fin_cases k <;> simp [cutReflection, heightShift, add_comm]
  have hT : ∀ v, tangentMap (𝓡 3) (𝓡 3) cutReflection
      (tangentMap (𝓡 3) (𝓡 3) (heightShift h) v) =
      tangentMap (𝓡 3) (𝓡 3) (heightShift (-h))
        (tangentMap (𝓡 3) (𝓡 3) cutReflection v) := fun v => by
    rw [← comp_apply (f := tangentMap (𝓡 3) (𝓡 3) cutReflection), ← tangentMap_comp hR (hd h),
      hcomp, tangentMap_comp (hd _) hR]
    rfl
  refine Prod.ext ?_ (image_empty _).symm
  simp only [RibbonPicture.mirrored, RibbonPicture.map, RibbonPicture.ribbons, image_image]
  refine image_congr fun d _ => ?_
  refine Prod.ext (hT _) (Prod.ext ?_ rfl)
  refine (congrArg (negVector (𝓡 3)) (hT d.direction)).trans ?_
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (map_neg (mfderiv (𝓡 3) (𝓡 3) _ _) _).symm)

/-- New colours commute with the reflection. -/
theorem RibbonPicture.mirrored_mapColours (P : SpacePicture κ (NoCoupon κ)) (f : κ → κ) :
    (P.mapColours f (fun {_ _} box => box.elim) : SpacePicture κ (NoCoupon κ)).mirrored =
      P.mirrored.mapColours f (fun {_ _} box => box.elim) := by
  refine Prod.ext ?_ (image_empty _).symm
  show _ '' (_ '' _) = _ '' (_ '' _)
  rw [image_image, image_image]
  rfl

/-- Moving a picture commutes with renaming its colours. -/
private lemma map_mapColours' (j : Space → Space) (P : SpacePicture κ (NoCoupon κ)) (f : κ → κ) :
    ((P.mapColours f (fun {_ _} box => box.elim) : SpacePicture κ (NoCoupon κ)).map j :
        SpacePicture κ (NoCoupon κ)) =
      (P.map j : SpacePicture κ (NoCoupon κ)).mapColours f (fun {_ _} box => box.elim) := by
  refine Prod.ext ?_ ?_ <;>
  · show _ '' (_ '' _) = _ '' (_ '' _)
    rw [image_image, image_image]
    try rfl

/-- A drawing of a diagram is one of the diagram with its ends replaced by equal ones. -/
private lemma isDrawing_copy {P : SpacePicture κ (NoCoupon κ)} {s' t t' : List (TangleEnd κ)}
    {d : SlicedTangle κ (NoCoupon κ) s t} (h : IsDrawing P d) (hs : s = s') (ht : t = t') :
    IsDrawing P (d.copy hs ht) := by
  subst hs; subst ht; exact h

/-- Recolouring by colours that keep the ends of a straight row keeps the row. -/
theorem IsStraightRow.mapColours {P : SpacePicture κ (NoCoupon κ)} {a b : ℝ}
    (h : IsStraightRow P s x a b) {f : κ → κ} (hf : ∀ e ∈ s, f e.1 = e.1) :
    IsStraightRow
      (P.mapColours f (fun {_ _} box => box.elim) : SpacePicture κ (NoCoupon κ)) s x a b := by
  refine ⟨h.strictMono, h.abs_lt, eq_empty_of_forall_notMem fun c _ => c.2.box.elim,
    fun j y hy => ?_, ?_⟩
  · rw [RibbonPicture.mapColours, RibbonPicture.ribbonSet_mapEnds]
    exact h.covered j y hy
  · rintro _ ⟨d, hd, rfl⟩ hm
    rw [RibbonPoint.proj_mapEnd] at hm
    obtain ⟨j, h0, h2, hl, ⟨hc, hs⟩, hd0, hd2⟩ := h.straight d hd hm
    refine ⟨j, h0, h2, hl, ⟨?_, hs⟩, hd0, hd2⟩
    show f d.colour = _
    rw [hc]
    exact hf _ (List.getElem_mem _)

/-- **The drawing of a double.** The content above the plane of each index has a half diagram such
that a cut graph with two of these contents, reflected and recoloured, is isotopic to a drawing of
the one half diagram upside down followed by the other; a half diagram is drawn by the upper part
of an isotopic graph. -/
theorem exists_double_drawing {ι : Type v} (P : ι → SpacePicture κ (NoCoupon κ))
    (hP : ∀ i, ∃ G : Graph κ, IsCut G s x (1 / 2) 1 ∧
      (RibbonPicture.ofGraph G.1).restrict (columnBox (1 / 2) (5 / 2)) = P i) :
    ∃ d : ι → SlicedTangle κ (NoCoupon κ) s [],
      (∀ (G : Graph κ) (i : ι), IsCut G s x (1 / 2) 1 →
        (RibbonPicture.ofGraph G.1).restrict (columnBox (1 / 2) (5 / 2)) = P i →
        ∃ G' : Graph κ, G.IsIsotopic G' ∧
          IsDrawing (((RibbonPicture.ofGraph G'.1).restrict (columnBox (1 / 2) (5 / 2))).map
            (heightShift (-(3 / 2)))) (d i)) ∧
      ∀ (G : Graph κ) (i j : ι) (f : κ → κ) (hf : s.map (Prod.map f _root_.id) = s),
        IsCut G s x (-1) 1 →
        (RibbonPicture.ofGraph G.1).restrict (columnBox (1 / 2) (5 / 2)) = P j →
        (RibbonPicture.ofGraph (G.mirrored.substitute f fun {_ _} box => box.elim :
          Graph κ).1).restrict (columnBox (1 / 2) (5 / 2)) = P i →
        ∃ K : Graph κ, (G.mirrored.substitute f fun {_ _} box => box.elim : Graph κ).IsIsotopic K ∧
          IsDrawing (RibbonPicture.ofGraph K.1)
            ((((d j).mapColours f fun {_ _} box => box.elim : SlicedTangle κ (NoCoupon κ) _ _).copy
              hf (List.map_nil (f := Prod.map f _root_.id))).upsideDown.comp (d i)) := by
  choose d hd using fun i => exists_half_diagram (P i) (hP i)
  refine ⟨d, fun G i hG hGi => (hd i G hG hGi).imp fun _ h => ⟨h.1, h.2.2.2⟩,
    fun G i j f hf hG hGj hGi => ?_⟩
  have hfe : ∀ e ∈ s, f e.1 = e.1 := fun e he => by
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem he
    exact (congrArg Prod.fst ((List.getElem_map (Prod.map f _root_.id)
      (h := by simpa using hn)).symm.trans (List.getElem_of_eq hf _))).trans rfl
  obtain ⟨G₁, hiso₁, hmem₁, hoff₁, hdraw₁⟩ := hd j G
    ⟨hG.row.mono (by norm_num) le_rfl, hG.mem⟩ hGj
  have hkeep₁ : ∀ a b, -5 / 2 ≤ a → b ≤ 1 / 2 →
      (pic G₁).restrict (columnBox a b) = (pic G).restrict (columnBox a b) := fun a b _ hb =>
    hoff₁ _ (disjoint_image_heightShift_modelBox (.inl (by linarith)))
  set H : Graph κ := G₁.mirrored.substitute f fun {_ _} box => box.elim
  have hpicH : ∀ U, (pic H).restrict U = ((pic G₁).restrict
      (cutReflection ⁻¹' U)).mirrored.mapColours f (fun {_ _} box => box.elim) := fun U => by
    show (RibbonPicture.ofGraph (G₁.mirrored.substitute f _).1).restrict U = _
    rw [RibbonPicture.ofGraph_substitute, RibbonPicture.ofGraph_mirrored, RibbonPicture.mapColours,
      RibbonPicture.restrict_mapEnds, RibbonPicture.restrict_mirrored]
    rfl
  have hmemH : ∀ z ∈ (pic H).points, |z 0| < 1 ∧ |z 1| < 5 / 2 ∧ |z 2| < 1 := fun z hz => by
    rw [show pic H = _ from RibbonPicture.ofGraph_substitute f (fun {_ _} => Empty.elim) _,
      RibbonPicture.mapColours,
      RibbonPicture.points_mapEnds, RibbonPicture.ofGraph_mirrored,
      RibbonPicture.points_mirrored] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simpa [cutReflection] using hmem₁ w (.inl hw)
  have hrowH : ∀ a b, -1 ≤ a → b ≤ 1 / 2 →
      IsStraightRow (pic H) s x (-b) (-a) := fun a b ha hb => by
    have h : IsStraightRow (pic G₁) s x a b :=
      (hG.row.mono ha (hb.trans (by norm_num))).congr (hkeep₁ a b (by linarith) hb)
    rw [show pic H = _ from RibbonPicture.ofGraph_substitute f (fun {_ _} => Empty.elim) _,
      RibbonPicture.ofGraph_mirrored]
    exact h.mirrored.mapColours hfe
  have hHi : (pic H).restrict (columnBox (1 / 2) (5 / 2)) = P i := by
    rw [hpicH, cutReflection_preimage_columnBox, hkeep₁ _ _ (by norm_num) (by norm_num), ← hGi,
      RibbonPicture.ofGraph_substitute, RibbonPicture.ofGraph_mirrored, RibbonPicture.mapColours,
      RibbonPicture.mapColours, RibbonPicture.restrict_mapEnds, RibbonPicture.restrict_mirrored,
      cutReflection_preimage_columnBox]
  obtain ⟨G₂, hiso₂, hmem₂, hoff₂, hdraw₂⟩ := hd i H
    ⟨by simpa using hrowH (-1) (-(1 / 2)) le_rfl (by norm_num), hmemH⟩ hHi
  have hkeep₂ : ∀ a b, b ≤ 1 / 2 →
      (pic G₂).restrict (columnBox a b) = (pic H).restrict (columnBox a b) := fun a b hb =>
    hoff₂ _ (disjoint_image_heightShift_modelBox (.inl (by linarith)))
  -- the content below the plane
  have hlow : IsDrawing (((pic G₂).restrict (columnBox (-(5 / 2)) (-(1 / 2)))).map
      (heightShift (3 / 2))) (((d j).mapColours f fun {_ _} box => box.elim :
        SlicedTangle κ (NoCoupon κ) _ _).copy hf
          (List.map_nil (f := Prod.map f _root_.id))).upsideDown := by
    rw [hkeep₂ _ _ (by norm_num), hpicH, cutReflection_preimage_columnBox, neg_neg, neg_neg]
    have h := (isDrawing_copy (hdraw₁.mapColours (f := f) (g := fun {_ _} box => box.elim)) hf
      (List.map_nil (f := Prod.map f _root_.id))).mirrored
    rw [RibbonPicture.mirrored_mapColours, RibbonPicture.mirrored_map_heightShift, neg_neg,
      ← map_mapColours'] at h
    exact h
  obtain ⟨K₀, hK₀iso, hK₀⟩ := exists_isIsotopic_heightShift G₂ (3 / 2)
  obtain ⟨W, hWiso, hW⟩ := exists_isIsotopic_heightChange K₀ (g := fun y => y / 3 - 1 / 2)
    (by fun_prop) fun y => by simp [deriv_div_const]
  have hsq : heightChange (fun y => y / 3 - 1 / 2) = stackSqueeze := funext fun z =>
    PiLp.ext fun k => by fin_cases k <;> simp [heightChange]
  rw [hsq] at hW
  refine ⟨W, ((hiso₁.mirrored.substitute).trans _ _ _ hiso₂).trans _ _ _
    (hK₀iso.trans _ _ _ hWiso), ?_⟩
  have hres : ∀ a b, (pic K₀).restrict (columnBox a b) =
      ((pic G₂).restrict (columnBox (a - 3 / 2) (b - 3 / 2))).map (heightShift (3 / 2)) :=
    fun a b => by
      rw [show pic K₀ = _ from hK₀, RibbonPicture.restrict_map, heightShift_preimage_columnBox]
  have hbnd : ∀ z ∈ (pic K₀).points, |z 0| < 1 ∧ (-1 < z 1 ∧ z 1 < 4) ∧ |z 2| < 1 := fun z hz => by
    rw [show pic K₀ = _ from hK₀, RibbonPicture.points_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨h0, h1, h2⟩ := hmem₂ w hw
    refine ⟨by simpa [heightShift] using h0, ?_, by simpa [heightShift] using h2⟩
    rw [heightShift_apply_one]
    constructor <;> linarith [abs_lt.1 h1]
  have hnone : ∀ a b, (b ≤ -1 ∨ 4 ≤ a) → ((pic K₀).restrict (columnBox a b)).points = ∅ := by
    refine fun a b hab => eq_empty_of_forall_notMem fun z hz => ?_
    rcases hz with ⟨r, ⟨hr, hm⟩, rfl⟩ | hz
    · obtain ⟨-, h1, -⟩ := hbnd _ (.inl ⟨r, hr, rfl⟩)
      rcases hab with h | h <;> linarith [hm.2.2.1, hm.2.2.2, h1.1, h1.2]
    · obtain ⟨c, -, -⟩ := mem_iUnion₂.1 hz
      exact c.2.box.elim
  have hdrawn := isDrawing_squeeze_stacked (T := K₀) (s := []) (t := s) (u := []) (y := x)
    (d₁ := ((d j).mapColours f fun {_ _} box => box.elim :
        SlicedTangle κ (NoCoupon κ) _ _).copy hf
          (List.map_nil (f := Prod.map f _root_.id)) |>.upsideDown)
    (d₂ := d i) (isStraightRow_nil (hnone _ _ (.inl le_rfl))) ?_
    (isStraightRow_nil (hnone _ _ (.inr le_rfl))) ?_ ?_
  · refine (show RibbonPicture.ofGraph W.1 = _ from hW) ▸ ?_
    rwa [RibbonPicture.restrict_eq_self] at hdrawn
    rw [RibbonPicture.points_map]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h0, ⟨h1, h1'⟩, h2⟩ := hbnd z hz
    intro k
    fin_cases k
    · simpa using h0.le
    · show |stackSqueeze z 1| ≤ 1
      rw [stackSqueeze_apply_one, abs_le]
      constructor <;> linarith
    · simpa using h2.le
  · have hrow : IsStraightRow (pic G₂) s x (-(1 / 2)) (1 / 2) := by
      refine IsStraightRow.congr ?_ (hkeep₂ _ _ le_rfl)
      simpa using hrowH (-(1 / 2)) (1 / 2) (by norm_num) le_rfl
    rw [show RibbonPicture.ofGraph K₀.1 = _ from hK₀]
    have := hrow.map_heightShift (3 / 2)
    convert this using 1 <;> norm_num
  · rw [closedBox_eq_columnBox, show RibbonPicture.ofGraph K₀.1 = pic K₀ from rfl, hres]
    convert hlow using 4 <;> norm_num
  · rw [show RibbonPicture.ofGraph K₀.1 = pic K₀ from rfl, hres,
      show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, show (4 : ℝ) - 3 / 2 = 5 / 2 by norm_num,
      show ((((pic G₂).restrict (columnBox (1 / 2) (5 / 2))).map (heightShift (3 / 2)) :
        SpacePicture κ (NoCoupon κ)).map (heightShift (-3)) : SpacePicture κ (NoCoupon κ)) =
        ((pic G₂).restrict (columnBox (1 / 2) (5 / 2))).map (heightShift (-(3 / 2))) from ?_]
    · exact hdraw₂
    · have hd : ∀ h : ℝ, MDifferentiable (𝓡 3) (𝓡 3) (heightShift h) := fun h =>
        (contDiff_axisAffine _ _).contMDiff.mdifferentiable (by simp)
      rw [RibbonPicture.map_map _ (hd _) (hd _)]
      congr 1
      funext z
      ext k
      fin_cases k <;> simp [heightShift]; ring

end Canon.Skein

end
