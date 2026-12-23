/-
Tests for the homology of closed composites.
-/
import Canon.FoamCategories.Sl2.LinkHomology
import Canon.Khovanov.KhovanovHomology.Sanity
import Canon.Lemmas.FurtherTheory.FoamCategories.KhovanovComplex
import Canon.Lemmas.FurtherTheory.Khovanov.CrossinglessDiagram
import Canon.Lemmas.FoamCategories.Sl2.DrawnDiagrams
import Canon.Lemmas.FoamCategories.Sl2.SaddleNonzero
import Canon.Lemmas.FoamCategories.Sl2.TrivialDegrees
import Canon.Lemmas.FoamCategories.Sl2.WebHom
import Canon.Lemmas.Khovanov.PieceComplexBaseChange
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Tactic

/-!
# Tests for the homology of closed composites

* Link: the complex is the Khovanov complex of the oriented diagram and its homology is Khovanov
  homology, in every degree, also with coefficients in a field.  So neither depends on the composite
  that draws the diagram or on the diagram of the link.
* The groups of the complex are free, of finite rank in total.
* The domain: its composites draw sliced diagrams of links, two open strands are outside, and
  every link diagram is met, also from the labels of Lauda, Queffelec and Rose.
* Webs: a composite without crossings has a free group for the labellings of its circles by cups
  with one or no dot.  The empty diagram and the circle are examples.
* Curls: before the renormalisation by the writhe a curl multiplies by `q` or `q⁻¹`, afterwards
  it does nothing.
* The sign of the degree: on `1, 1` the dots have degree `-2`, and no positive degree occurs.
* The Hopf link with both orientations and the trefoil, in every bidegree, both for the homology
  and for the complex itself.
* The letters `T` and `T⁻¹` draw positive and negative crossings, and their Hopf links differ.
-/

namespace FoamCat.Sl2.LinkHomologySanity

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

variable {m : ℕ} {ℓ : Labels m}

/-! ### Khovanov's complex -/

/-- Link. The complex is, up to homotopy, the Khovanov complex of the oriented diagram, in every
degree. -/
theorem khComplex_khovanovComplex (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) (k : ℤ) :
    Nonempty (HomotopyEquiv (khComplex hℓ w hw o k)
      (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (KhovanovB.khovanovComplex (linkDiagram ℓ w) o k))) :=
  FurtherTheory.SkewHowe.nonempty_khComplex_homotopyEquiv hℓ w hw o k

/-- Link. The groups are the Khovanov homology of the oriented diagram, in every bidegree. -/
theorem equiv_khovanovHomology (hℓ : IsClosedLabels ℓ)
    (w : List (Letter m)) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (o : (linkDiagram ℓ w).Orientation) (h k : ℤ) :
    Nonempty (linkHomology hℓ w hw o h k ≃+
      KhovanovB.khovanovHomology (linkDiagram ℓ w) o h k) :=
  FurtherTheory.Sl2Homology.nonempty_equiv_khovanov hℓ w hw o h k

/-- Fields. With scalars extended to a field `𝕜` the complex becomes one of vector spaces, as in
Lauda, Queffelec and Rose, and its homology becomes the Khovanov homology over `𝕜`. -/
theorem equiv_homology_field (𝕜 : Type) [Field 𝕜] (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) (h k : ℤ) :
    Nonempty (((((forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).inv ⋙
      ModuleCat.extendScalars (Int.castRingHom 𝕜)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (khComplex hℓ w hw o k)).homology h ≃ₗ[𝕜] KhovanovB.homology 𝕜 (linkDiagram ℓ w) o h k) := by
  obtain ⟨e⟩ := khComplex_khovanovComplex hℓ w hw o k
  exact KhovanovB.nonempty_tensor_homology_equiv 𝕜 e

/-- The complex is the part of degree `k` of `HOM(1_ℓ, -)` on the complex of webs multiplied by `q`
to the writhe. -/
theorem khComplex_renormalised (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) (k : ℤ) :
    Nonempty (khComplex hℓ w hw o k ≅
      ((homDegree ℓ k).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (((FoamZero.shift _ _ (-(linkDiagram ℓ w).writhe o)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (linkComplex hℓ w hw o).1)) :=
  ⟨(NatIso.mapHomologicalComplex (FurtherTheory.ShiftedHoms.homsIso ℓ
    (sub_eq_add_neg k ((linkDiagram ℓ w).writhe o)).symm) (ComplexShape.up ℤ)).app _⟩

/-- Property. The complex consists of free abelian groups of finite rank, of which, over all
degrees, only finitely many are not zero. -/
theorem khComplex_finite (hℓ : IsClosedLabels ℓ)
    (w : List (Letter m)) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (o : (linkDiagram ℓ w).Orientation) :
    (∀ i k : ℤ, Module.Free ℤ ((khComplex hℓ w hw o k).X i) ∧
      Module.Finite ℤ ((khComplex hℓ w hw o k).X i)) ∧
    {p : ℤ × ℤ | ¬ IsZero ((khComplex hℓ w hw o p.2).X p.1)}.Finite := by
  refine ⟨fun i k => FurtherTheory.Sl2Foam.free_hom hℓ _ _, ((linkComplex hℓ w hw o).2.biUnion
    fun i _ => ((FurtherTheory.Sl2Foam.finite_setOf_nontrivial_hom hℓ
      ((linkComplex hℓ w hw o).1.X i)).preimage
        (f := fun k : ℤ => -(k - (linkDiagram ℓ w).writhe o)) fun a _ b _ h => by
          simpa using h).image (Prod.mk i)).subset ?_⟩
  rintro ⟨i, k⟩ h
  refine Set.mem_biUnion (x := i) (fun hz => h ((homDegree ℓ _).map_isZero hz)) ⟨k, ?_, rfl⟩
  by_contra hk
  exact h (@AddCommGrpCat.isZero_of_subsingleton _ (not_nontrivial_iff_subsingleton.1 hk))

/-! ### The link alone matters -/

section

variable {m' : ℕ} {ℓ' : Labels m'}

/-- A composite has the Khovanov homology of every oriented diagram that differs from its own by a
relabelling. -/
theorem equiv_of_isoCarrying (hℓ : IsClosedLabels ℓ)
    (w : List (Letter m)) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (o : (linkDiagram ℓ w).Orientation) {D : Diagram.PD} {o' : D.Orientation}
    (hD : D.IsoCarrying (linkDiagram ℓ w) o'.out o.out) (h k : ℤ) :
    Nonempty (linkHomology hℓ w hw o h k ≃+ KhovanovB.khovanovHomology D o' h k) := by
  obtain ⟨e⟩ := equiv_khovanovHomology hℓ w hw o h k
  obtain ⟨f⟩ := KhovanovB.KhovanovHomologySanity.khovanovHomology_of_isoCarrying D _ o' o hD
    D.isPlanar h k
  exact ⟨e.trans f.toAddEquiv⟩

/-- Property. Two composites that draw one oriented diagram, on any uprights and with any letters,
have the same groups. -/
theorem equiv_of_same_diagram (hℓ : IsClosedLabels ℓ) (hℓ' : IsClosedLabels ℓ')
    {w : List (Letter m)} {w' : List (Letter m')} (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (hw' : wordAct Letter.act w' (some ℓ') = some ℓ') {o : (linkDiagram ℓ w).Orientation}
    {o' : (linkDiagram ℓ' w').Orientation}
    (hD : (linkDiagram ℓ' w').IsoCarrying (linkDiagram ℓ w) o'.out o.out) (h k : ℤ) :
    Nonempty (linkHomology hℓ w hw o h k ≃+ linkHomology hℓ' w' hw' o' h k) := by
  obtain ⟨e⟩ := equiv_of_isoCarrying hℓ w hw o hD h k
  obtain ⟨f⟩ := equiv_khovanovHomology hℓ' w' hw' o' h k
  exact ⟨e.trans f.symm⟩

/-- Property. Two composites whose oriented diagrams differ by a Reidemeister move have the same
groups, so these are an invariant of the oriented link. -/
theorem equiv_of_reidemeisterMove (hℓ : IsClosedLabels ℓ) (hℓ' : IsClosedLabels ℓ')
    {w : List (Letter m)} {w' : List (Letter m')} (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (hw' : wordAct Letter.act w' (some ℓ') = some ℓ') {o : (linkDiagram ℓ w).Orientation}
    {o' : (linkDiagram ℓ' w').Orientation} {τ}
    (hτ : Diagram.PD.IsOrientedReidemeisterMove τ ⟨linkDiagram ℓ w, o⟩ ⟨linkDiagram ℓ' w', o'⟩)
    (h k : ℤ) :
    Nonempty (linkHomology hℓ w hw o h k ≃+ linkHomology hℓ' w' hw' o' h k) := by
  obtain ⟨e⟩ := equiv_khovanovHomology hℓ w hw o h k
  obtain ⟨f⟩ := equiv_khovanovHomology hℓ' w' hw' o' h k
  obtain ⟨g⟩ : Nonempty (KhovanovB.khovanovHomology (linkDiagram ℓ w) o h k ≃ₗ[ℤ]
      KhovanovB.khovanovHomology (linkDiagram ℓ' w') o' h k) := by
    rcases hτ with ⟨hm, -⟩ | ⟨hm, -⟩
    · exact KhovanovB.KhovanovHomologySanity.khovanovHomology_of_isOrientedMove τ _ _ hm
        (linkDiagram ℓ w).isPlanar (linkDiagram ℓ' w').isPlanar h k
    · exact (KhovanovB.KhovanovHomologySanity.khovanovHomology_of_isOrientedMove τ _ _ hm
        (linkDiagram ℓ' w').isPlanar (linkDiagram ℓ w).isPlanar h k).map LinearEquiv.symm
  exact ⟨(e.trans g.toAddEquiv).trans f.symm⟩

end

/-! ### The domain -/

/-- Domain. A composite on which the homology is defined is a sliced diagram of a link: its rows
fit together and no strand ends on the boundary. -/
theorem domain_isSliced (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) : Diagram.IsSliced (linkRows (some ℓ) w) 0 0 :=
  isSliced_linkRows_zero hℓ hw

/-- Domain. The crossing of two open strands is not a sliced diagram of a link and is outside the
domain: its labels are not closed. -/
theorem domain_excludes_strands :
    ¬ IsClosedLabels SaddleNonzero.oneOne ∧
      ¬ Diagram.IsSliced (linkRows (some SaddleNonzero.oneOne)
        [.crossing ((1, 0) : Step 2)]) 0 0 :=
  ⟨fun h => h 0 rfl, by decide +kernel⟩

/-- Domain. The boundary of Lauda, Queffelec and Rose, the labels `0` and then `2` in their
numbering of the uprights, is here the labels `2` and then `0`, and it is enough: every oriented
link diagram is, up to relabelling, that of a composite from such a sequence to itself, whose
groups are its Khovanov homology. -/
theorem domain_canonical (D : Diagram.PD) (o' : D.Orientation) :
    ∃ (B : ℕ) (w : List (Letter (2 * B))),
      let ℓ : Labels (2 * B) := fun j => if (j : ℕ) < B then 2 else 0
      ∃ (hℓ : IsClosedLabels ℓ) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
        (o : (linkDiagram ℓ w).Orientation), D.IsoCarrying (linkDiagram ℓ w) o'.out o.out ∧
          ∀ h k : ℤ, Nonempty (linkHomology hℓ w hw o h k ≃+
              KhovanovB.khovanovHomology D o' h k) := by
  obtain ⟨B, hB⟩ := exists_ladder_diagram D ladderMoves_draws
  obtain ⟨rows, -, ⟨W, ℓ, hW, hl, rfl⟩, hiso⟩ := hB B le_rfl
  obtain rfl : ℓ = fun j : Fin (2 * B) => if (j : ℕ) < B then (2 : Fin 3) else 0 := by
    funext j
    have h' : some (ℓ j) =
        (List.replicate B (2 : Fin 3) ++ List.replicate B 0)[(j : ℕ)]? := by
      rw [← hl, List.getElem?_ofFn, dif_pos j.isLt]
    simp only [List.getElem?_append, List.length_replicate, List.getElem?_replicate] at h'
    split_ifs at h' ⊢ <;> simp_all
  have hℓ : IsClosedLabels fun j : Fin (2 * B) => if (j : ℕ) < B then (2 : Fin 3) else 0 :=
    fun j => by dsimp only; split_ifs <;> decide
  obtain ⟨e, r, hvia⟩ := (Diagram.PD.iso_iff _ _).1 hiso
  have hD := hvia.symm
  have hcarry : D.IsoCarrying _ o'.out (hD.mapOrientation o').out :=
    ⟨hD.1, _, _, hD.2.1, hD.2.2, fun c i => hD.mapOrientation_out o' (c, i)⟩
  exact ⟨B, W, hℓ, hW, hD.mapOrientation o', hcarry,
    fun h k => equiv_of_isoCarrying hℓ W hW _ hcarry h k⟩

/-! ### Webs -/

/-- Value. A composite without crossings is a closed web. Its complex is a single free group, in
homological degree `0`, with a basis of the labellings of the circles by cups without a dot, of
degree `1`, and with one dot, of degree `-1`: for `c` circles these are `2 ^ c` in all degrees. -/
theorem web_complex (hℓ : IsClosedLabels ℓ)
    (w : List (Letter m)) (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (hc : (linkDiagram ℓ w).numCrossings = 0) (o : (linkDiagram ℓ w).Orientation) (k : ℤ) :
    Nonempty (HomotopyEquiv (khComplex hℓ w hw o k)
      ((HomologicalComplex.single AddCommGrpCat (ComplexShape.up ℤ) 0).obj (AddCommGrpCat.of
        ({c : Fin (linkDiagram ℓ w).loops → Bool //
          ∑ i, (if c i then (-1 : ℤ) else 1) = k} → ℤ)))) := by
  obtain ⟨e⟩ := khComplex_khovanovComplex hℓ w hw o k
  set K := ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (KhovanovB.khovanovComplex (linkDiagram ℓ w) o k)
  have hK : ∀ i : ℤ, i ≠ 0 → IsZero (K.X i) := fun i hi => by
    have : Subsingleton (K.X i) :=
      FurtherTheory.Crossingless.subsingleton_khovanovComplex hc o k hi
    exact AddCommGrpCat.isZero_of_subsingleton _
  have : CochainComplex.IsStrictlyGE K 0 :=
    (CochainComplex.isStrictlyGE_iff K 0).2 fun i hi => hK i hi.ne
  have : CochainComplex.IsStrictlyLE K 0 :=
    (CochainComplex.isStrictlyLE_iff K 0).2 fun i hi => hK i hi.ne'
  obtain ⟨M, ⟨i⟩⟩ := CochainComplex.exists_iso_single K 0
  obtain ⟨f⟩ := equiv_khovanovHomology hℓ w hw o 0 k
  obtain ⟨g⟩ := (FurtherTheory.Crossingless.khovanovHomology_linearEquiv hc o 0 k).2
  have j : M ≅ AddCommGrpCat.of _ :=
    (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) (0 : ℤ) M).symm ≪≫
      (e.trans (HomotopyEquiv.ofIso i)).symm.toHomologyIso 0 ≪≫
        (f.trans g.toAddEquiv).toAddCommGrpIso
  exact ⟨e.trans (HomotopyEquiv.ofIso (i ≪≫ (HomologicalComplex.single _ _ 0).mapIso j))⟩

/-- Diagrams without crossings and with equally many circles differ by a relabelling. -/
theorem isoCarrying_of_crossingless {D D' : Diagram.PD} (hD : D.numCrossings = 0)
    (hD' : D'.numCrossings = 0) (hl : D.loops = D'.loops) (dir : D.Dart → Bool)
    (dir' : D'.Dart → Bool) : D.IsoCarrying D' dir dir' := by
  have : IsEmpty D.Crossing := ⟨fun c => absurd c.isLt (by simp [hD])⟩
  have : IsEmpty D'.Crossing := ⟨fun c => absurd c.isLt (by simp [hD'])⟩
  exact ⟨hl, Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

/-- Value. The empty composite is the empty diagram: its only group is infinite cyclic, in the
bidegree `0, 0`. -/
theorem empty_diagram (hℓ : IsClosedLabels ℓ)
    (o : (linkDiagram ℓ []).Orientation) (h k : ℤ) :
    ((h, k) = (0, 0) → Nonempty (linkHomology hℓ [] rfl o h k ≃+ ℤ)) ∧
      ((h, k) ≠ (0, 0) → IsZero (linkHomology hℓ [] rfl o h k)) := by
  let o' : (Diagram.Example.unlink 0).Orientation :=
    ⟨fun _ => true, by decide, by decide, fun _ => true⟩
  have hD := isoCarrying_of_crossingless (D := Diagram.Example.unlink 0) rfl
    (show (Diagram.Sliced.toPD []).numCrossings = 0 by decide +kernel)
    (show 0 = (Diagram.Sliced.toPD []).loops by decide +kernel) o'.out o.out
  obtain ⟨e⟩ := equiv_of_isoCarrying hℓ [] rfl o hD h k
  obtain ⟨⟨a⟩, b⟩ := KhovanovB.KhovanovHomologySanity.khovanovHomology_empty o'
  refine ⟨fun hk => ?_, fun hk => @AddCommGrpCat.isZero_of_subsingleton _
    (@Equiv.subsingleton _ _ e.toEquiv (b h k hk))⟩
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
  exact ⟨e.trans a.toAddEquiv⟩

/-- The sequence `2, 0` has no label `1`. -/
theorem closed_twoZero : IsClosedLabels SaddleNonzero.twoZero := fun j => by
  fin_cases j <;> decide

/-- The circle: a rung from the upright `0` to the upright `1` and the opposite one above it. -/
def circle : List (Letter 2) :=
  [.rung (.single ((1, 0) : Step 2)), .rung (.single ((-1, 0) : Step 2))]

/-- The circle is a composite from `2, 0` to itself. -/
theorem wordAct_circle :
    wordAct Letter.act circle (some SaddleNonzero.twoZero) = some SaddleNonzero.twoZero := by
  decide

/-- Value. The circle has an infinite cyclic group for the cup, in the bidegree `0, 1`, and for the
dotted cup, in the bidegree `0, -1`, and no other group. -/
theorem circle_homology (o : (linkDiagram SaddleNonzero.twoZero circle).Orientation) (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (1 : ℤ)), (0, -1)] →
      Nonempty (linkHomology closed_twoZero circle wordAct_circle o h k ≃+ ℤ)) ∧
    ((h, k) ∉ [((0 : ℤ), (1 : ℤ)), (0, -1)] →
      IsZero (linkHomology closed_twoZero circle wordAct_circle o h k)) := by
  let o' : Diagram.Example.unknot.Orientation :=
    ⟨fun _ => true, by decide, by decide, fun _ => true⟩
  have hD := isoCarrying_of_crossingless (D := Diagram.Example.unknot)
    (D' := linkDiagram SaddleNonzero.twoZero circle) rfl
    (by decide +kernel) (by decide +kernel) o'.out o.out
  obtain ⟨e⟩ := equiv_of_isoCarrying closed_twoZero circle wordAct_circle o hD h k
  obtain ⟨⟨a⟩, ⟨b⟩, c⟩ := KhovanovB.KhovanovHomologySanity.khovanovHomology_unknot o'
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, fun hk => @AddCommGrpCat.isZero_of_subsingleton _
    (@Equiv.subsingleton _ _ e.toEquiv (c h k (by simpa using hk)))⟩
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  exacts [⟨e.trans a.toAddEquiv⟩, ⟨e.trans b.toAddEquiv⟩]

/-! ### Curls -/

/-- A curl: the circle with a crossing letter between its two halves. -/
def curl (e : ℤˣ) : List (Letter 2) :=
  [.rung (.single ((1, 0) : Step 2)), .crossing (e, 0), .rung (.single ((-1, 0) : Step 2))]

/-- A curl is a composite from `2, 0` to itself. -/
theorem wordAct_curl (e : ℤˣ) :
    wordAct Letter.act (curl e) (some SaddleNonzero.twoZero) = some SaddleNonzero.twoZero := by
  revert e
  decide

/-- A direction of the curl with the letter `T⁻¹`. -/
def curlPos : (linkDiagram SaddleNonzero.twoZero (curl (-1))).Orientation where
  out d := d.2 == 1 || d.2 == 2
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- A direction of the curl with the letter `T`. -/
def curlNeg : (linkDiagram SaddleNonzero.twoZero (curl 1)).Orientation where
  out d := d.2 == 1 || d.2 == 2
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- The curls have writhe `1` and `-1`. -/
theorem writhe_curl :
    (linkDiagram SaddleNonzero.twoZero (curl (-1))).writhe curlPos = 1 ∧
      (linkDiagram SaddleNonzero.twoZero (curl 1)).writhe curlNeg = -1 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- A direction of the circle. -/
def circleOrientation : (linkDiagram SaddleNonzero.twoZero circle).Orientation :=
  ⟨fun _ => true, by decide +kernel, by decide +kernel, fun _ => true⟩

/-- After the renormalisation by the writhe the curls have the groups of the circle. -/
theorem curl_circle (h k : ℤ) :
    Nonempty (linkHomology closed_twoZero (curl (-1)) (wordAct_curl _) curlPos h k ≃+
        linkHomology closed_twoZero circle wordAct_circle circleOrientation h k) ∧
      Nonempty (linkHomology closed_twoZero (curl 1) (wordAct_curl _) curlNeg h k ≃+
        linkHomology closed_twoZero circle wordAct_circle circleOrientation h k) :=
  ⟨equiv_of_reidemeisterMove closed_twoZero closed_twoZero (wordAct_curl _)
      wordAct_circle (τ := .inl (true, false)) (by decide +kernel) h k,
    equiv_of_reidemeisterMove closed_twoZero closed_twoZero (wordAct_curl _)
      wordAct_circle (τ := .inl (true, true)) (by decide +kernel) h k⟩

/-- Value. The groups of both curls are infinite cyclic in the bidegrees `0, 1` and `0, -1` and
vanish in all others. -/
theorem curl_homology (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (1 : ℤ)), (0, -1)] →
      Nonempty (linkHomology closed_twoZero (curl (-1)) (wordAct_curl _) curlPos h k ≃+ ℤ) ∧
      Nonempty (linkHomology closed_twoZero (curl 1) (wordAct_curl _) curlNeg h k ≃+ ℤ)) ∧
    ((h, k) ∉ [((0 : ℤ), (1 : ℤ)), (0, -1)] →
      IsZero (linkHomology closed_twoZero (curl (-1)) (wordAct_curl _) curlPos h k) ∧
      IsZero (linkHomology closed_twoZero (curl 1) (wordAct_curl _) curlNeg h k)) := by
  obtain ⟨⟨e⟩, ⟨f⟩⟩ := curl_circle h k
  obtain ⟨hv, hz⟩ := circle_homology circleOrientation h k
  exact ⟨fun hk => ⟨(hv hk).map e.trans, (hv hk).map f.trans⟩,
    fun hk => ⟨(hz hk).of_iso e.toAddCommGrpIso, (hz hk).of_iso f.toAddCommGrpIso⟩⟩

/-- Framing. Before the renormalisation by the writhe a positive curl multiplies by `q⁻¹` and a
negative one by `q`: the group of the circle in the degree `k` is found in the foams of degree
`k - 1` into the complex of webs of the positive curl, and in those of degree `k + 1` into that of
the negative one. -/
theorem curl_framing (h k : ℤ) :
    Nonempty ((((homDegree SaddleNonzero.twoZero (k - 1)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (linkComplex closed_twoZero (curl (-1)) (wordAct_curl _)
          curlPos).1).homology h ≃+
      linkHomology closed_twoZero circle wordAct_circle circleOrientation h k) ∧
    Nonempty ((((homDegree SaddleNonzero.twoZero (k + 1)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (linkComplex closed_twoZero (curl 1) (wordAct_curl _)
          curlNeg).1).homology h ≃+
      linkHomology closed_twoZero circle wordAct_circle circleOrientation h k) := by
  have h₁ : k - 1 = k - (linkDiagram SaddleNonzero.twoZero (curl (-1))).writhe curlPos := by
    rw [writhe_curl.1]
  have h₂ : k + 1 = k - (linkDiagram SaddleNonzero.twoZero (curl 1)).writhe curlNeg := by
    rw [writhe_curl.2, sub_neg_eq_add]
  rw [h₁, h₂]
  exact curl_circle h k

/-! ### The sign of the degree -/

/-- On `1, 1` a dot gives a foam of degree `-2` from the identity web to itself, and there is none
of positive degree. -/
theorem homDegree_dots :
    ¬ IsZero ((homDegree SaddleNonzero.oneOne (-2)).obj (FoamZero.web [] 0 rfl)) ∧
      ∀ k : ℤ, 0 < k →
        IsZero ((homDegree SaddleNonzero.oneOne k).obj (FoamZero.web [] 0 rfl)) := by
  refine ⟨fun hz => ?_, fun k hk => ?_⟩
  · have := AddCommGrpCat.subsingleton_of_isZero hz
    have hc := cellsDeg_of_eq (sub_mem (foamCell_mem_cellsDeg (x := some SaddleNonzero.oneOne)
      (p := []) (q := []) (π := Piece.dot 1) rfl rfl fun _ _ => rfl) (foamCell_mem_cellsDeg
        (p := []) (q := []) (π := Piece.dot 0) rfl rfl fun _ _ => rfl))
      (show _ = -(-2 : ℤ) - 0 by norm_num)
    have h := webHom_eq_iff.1 (@Subsingleton.elim _ this
      (webHom hc : (FoamZero.web [] (-(-2)) rfl : FoamZero.obj 2 (some SaddleNonzero.oneOne) ⟶
        FoamZero.obj 2 (some SaddleNonzero.oneOne)) ⟶ FoamZero.web [] 0 rfl)
      (webHom (zero_mem _)))
    rw [sub_zero] at h
    exact SaddleNonzero.dots_notMem h
  · refine @AddCommGrpCat.isZero_of_subsingleton _ ⟨fun η θ => ?_⟩
    obtain ⟨c, hc, rfl⟩ := exists_webHom η
    obtain ⟨d, hd, rfl⟩ := exists_webHom θ
    have h := sub_mem hc hd
    exact webHom_eq_iff.2 (foamIdeal_le_zeroIdeal (mem_foamIdeal_of_degree_neg (by omega) h.1 h.2))

/-! ### The Hopf link and the trefoil -/

/-- The plat closure of crossings `T` and `T⁻¹` of the two middle strands of four uprights. -/
def plat (c : List ℤˣ) : List (Letter 4) :=
  [.rung (.single ((1, 0) : Step 4)), .rung (.single ((1, 2) : Step 4))] ++
    c.map (fun e => .crossing (e, 1)) ++
      [.rung (.single ((-1, 2) : Step 4)), .rung (.single ((-1, 0) : Step 4))]

/-- A plat closure is a composite from `2, 0, 2, 0` to itself. -/
theorem wordAct_plat (c : List ℤˣ) :
    wordAct Letter.act (plat c) (some ![2, 0, 2, 0]) = some ![2, 0, 2, 0] := by
  have hc : List.foldr Letter.act (some ![1, 1, 1, 1])
      (c.map fun e => Letter.crossing ((e, 1) : Step 4)) = some ![1, 1, 1, 1] := by
    induction c with
    | nil => rfl
    | cons e c ih =>
      rw [List.map_cons, List.foldr_cons, ih]
      revert e
      decide
  unfold wordAct plat
  rw [List.foldr_append, List.foldr_append, show List.foldr Letter.act (some ![2, 0, 2, 0])
    [.rung (.single ((-1, 2) : Step 4)), .rung (.single ((-1, 0) : Step 4))] =
      some ![1, 1, 1, 1] by decide, hc]
  decide

/-- The sequence `2, 0, 2, 0` has no label `1`. -/
theorem closed_plat : IsClosedLabels (![2, 0, 2, 0] : Labels 4) := fun j => by
  fin_cases j <;> decide

/-- The Hopf link of two letters `T`, with the middle strands running the same way. -/
def hopfSame : (linkDiagram ![2, 0, 2, 0] (plat [1, 1])).Orientation where
  out d := d.2 == 0 || d.2 == 1
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- The Hopf link of two letters `T`, with the middle strands running opposite ways. -/
def hopfOpposite : (linkDiagram ![2, 0, 2, 0] (plat [1, 1])).Orientation where
  out d := if d.1.val = 0 then d.2 == 0 || d.2 == 3 else d.2 == 1 || d.2 == 2
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- The Hopf link of two letters `T⁻¹`, with the middle strands running the same way. -/
def hopfInverse : (linkDiagram ![2, 0, 2, 0] (plat [-1, -1])).Orientation where
  out d := d.2 == 0 || d.2 == 1
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- The trefoil of three letters `T`, with the middle strands running the same way. -/
def trefoilSame : (linkDiagram ![2, 0, 2, 0] (plat [1, 1, 1])).Orientation where
  out d := d.2 == 0 || d.2 == 1
  out_edge := by decide +kernel
  out_opp := by decide +kernel
  loopDir _ := true

/-- The unshifted homology of the Hopf diagram vanishes outside four bidegrees. -/
theorem subsingleton_bracketHomology_hopf (i j : ℤ)
    (h : (i, j) ∉ [((0 : ℤ), (-2 : ℤ)), (0, 0), (2, 2), (2, 4)]) :
    Subsingleton (KhovanovB.bracketHomology ℤ Diagram.Example.hopf i j) := by
  by_cases hx : ∃ x : KhovanovB.EnhancedState Diagram.Example.hopf, x.height = i ∧ x.qDegree = j
  · obtain ⟨x, rfl, rfl⟩ := hx
    have hmem := KhovanovB.HomologySanity.degree_mem KhovanovB.HomologySanity.degrees_hopf x
    generalize x.height = i at *
    generalize x.qDegree = j at *
    have hmem' : (i, j) ∈ [((0 : ℤ), (2 : ℤ)), (1, 0), (1, 2), (2, 0)] := by
      revert h
      exact (by decide : ∀ p ∈ _, p ∉ [((0 : ℤ), (-2 : ℤ)), (0, 0), (2, 2), (2, 4)] →
        p ∈ [((0 : ℤ), (2 : ℤ)), (1, 0), (1, 2), (2, 0)]) _ hmem
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hmem'
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hmem'
    exacts [KhovanovB.HomologySanity.bracketHomology_hopf_0_2 ℤ,
      KhovanovB.HomologySanity.bracketHomology_hopf_1_0 ℤ,
      KhovanovB.HomologySanity.bracketHomology_hopf_1_2 ℤ,
      KhovanovB.HomologySanity.bracketHomology_hopf_2_0 ℤ]
  · exact KhovanovB.HomologySanity.subsingleton_bracketHomology ℤ Diagram.Example.hopf i j
      fun x hx' => hx ⟨x, hx'⟩

/-- Value. The Hopf link with two positive crossings, in every bidegree. -/
theorem hopf_homology (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (0 : ℤ)), (0, 2), (2, 4), (2, 6)] →
      Nonempty (linkHomology closed_plat (plat [1, 1]) (wordAct_plat _) hopfSame h k ≃+ ℤ)) ∧
    ((h, k) ∉ [((0 : ℤ), (0 : ℤ)), (0, 2), (2, 4), (2, 6)] →
      IsZero (linkHomology closed_plat (plat [1, 1]) (wordAct_plat _) hopfSame h k)) := by
  obtain ⟨e⟩ := equiv_of_isoCarrying closed_plat (plat [1, 1]) (wordAct_plat _) hopfSame
    (D := Diagram.Example.hopf) (o' := Diagram.Example.hopfOrientation) (by decide +kernel) h k
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩, -⟩ := KhovanovB.KhovanovHomologySanity.khovanovHomology_hopf
  refine ⟨fun hk => ?_, fun hk => @AddCommGrpCat.isZero_of_subsingleton _
    (@Equiv.subsingleton _ _ e.toEquiv ?_)⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hk
    exacts [⟨e.trans a.toAddEquiv⟩, ⟨e.trans b.toAddEquiv⟩, ⟨e.trans c.toAddEquiv⟩,
      ⟨e.trans d.toAddEquiv⟩]
  · obtain ⟨hp, hn, -, -⟩ := KhovanovB.HomologySanity.card_sign_hopf
    refine (KhovanovB.KhovanovHomologySanity.bracketEquiv _ _ h k h (k - 2) (by rw [hn]; simp)
      (by rw [hn, hp]; simp)).toEquiv.subsingleton_congr.2
        (subsingleton_bracketHomology_hopf _ _ ?_)
    simpa [sub_eq_iff_eq_add] using hk

/-- Value. The Hopf link with two negative crossings, in every bidegree: the same composite with one
component reversed. -/
theorem hopf_opposite_homology (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (0 : ℤ)), (0, -2), (-2, -4), (-2, -6)] →
      Nonempty (linkHomology closed_plat (plat [1, 1]) (wordAct_plat _) hopfOpposite h k ≃+
        ℤ)) ∧
    ((h, k) ∉ [((0 : ℤ), (0 : ℤ)), (0, -2), (-2, -4), (-2, -6)] →
      IsZero (linkHomology closed_plat (plat [1, 1]) (wordAct_plat _) hopfOpposite
        h k)) := by
  obtain ⟨e⟩ := equiv_of_isoCarrying closed_plat (plat [1, 1]) (wordAct_plat _) hopfOpposite
    (D := Diagram.Example.hopf) (o' := Diagram.Example.hopfOrientationNeg) (by decide +kernel) h k
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩, -⟩ := KhovanovB.KhovanovHomologySanity.khovanovHomology_hopf_neg
  refine ⟨fun hk => ?_, fun hk => @AddCommGrpCat.isZero_of_subsingleton _
    (@Equiv.subsingleton _ _ e.toEquiv ?_)⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hk
    exacts [⟨e.trans a.toAddEquiv⟩, ⟨e.trans b.toAddEquiv⟩, ⟨e.trans c.toAddEquiv⟩,
      ⟨e.trans d.toAddEquiv⟩]
  · obtain ⟨-, -, hp, hn⟩ := KhovanovB.HomologySanity.card_sign_hopf
    refine (KhovanovB.KhovanovHomologySanity.bracketEquiv _ _ h k (h + 2) (k + 4) (by rw [hn]; simp)
      (by rw [hn, hp]; simp)).toEquiv.subsingleton_congr.2
        (subsingleton_bracketHomology_hopf _ _ ?_)
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk ⊢
    omega

/-- Turning. A crossing of strands that run opposite ways is a turned crossing of strands that run
the same way: two letters `T` of opposite strands have the groups of two letters `T⁻¹` of strands
that run the same way, which are not turned. -/
theorem turned_crossings (h k : ℤ) :
    turnShift ![2, 0, 2, 0] (plat [-1, -1]) hopfInverse = 0 ∧
      Nonempty (linkHomology closed_plat (plat [1, 1]) (wordAct_plat _) hopfOpposite h k ≃+
        linkHomology closed_plat (plat [-1, -1]) (wordAct_plat _) hopfInverse h k) :=
  ⟨by decide +kernel, equiv_of_same_diagram closed_plat closed_plat (wordAct_plat _)
    (wordAct_plat _) (by decide +kernel) h k⟩

/-- Value. The trefoil with three positive crossings, in every bidegree, with its torsion. -/
theorem trefoil_homology (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (1 : ℤ)), (0, 3), (2, 5), (3, 9)] → Nonempty (linkHomology
      closed_plat (plat [1, 1, 1]) (wordAct_plat _) trefoilSame h k ≃+ ℤ)) ∧
    ((h, k) = (3, 7) → Nonempty (linkHomology closed_plat (plat [1, 1, 1]) (wordAct_plat _)
      trefoilSame h k ≃+ ZMod 2)) ∧
    ((h, k) ∉ [((0 : ℤ), (1 : ℤ)), (0, 3), (2, 5), (3, 9), (3, 7)] → IsZero (linkHomology
      closed_plat (plat [1, 1, 1]) (wordAct_plat _) trefoilSame h k)) := by
  obtain ⟨e⟩ := equiv_of_isoCarrying closed_plat (plat [1, 1, 1]) (wordAct_plat _)
    trefoilSame (D := KhovanovB.BasicSanity.trefoil)
    (o' := KhovanovB.HomologySanity.trefoilOrientation) (by decide +kernel) h k
  obtain ⟨⟨a⟩, ⟨b⟩, ⟨c⟩, ⟨d⟩, ⟨t⟩, z⟩ := KhovanovB.KhovanovHomologySanity.khovanovHomology_trefoil
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => @AddCommGrpCat.isZero_of_subsingleton _
    (@Equiv.subsingleton _ _ e.toEquiv (z h k hk))⟩
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hk
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hk
    exacts [⟨e.trans a.toAddEquiv⟩, ⟨e.trans b.toAddEquiv⟩, ⟨e.trans c.toAddEquiv⟩,
      ⟨e.trans d.toAddEquiv⟩]
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
    exact ⟨e.trans t⟩

/-! ### The complexes of these links -/

/-- Value. The complex of the Hopf link with two positive crossings has homology in the homological
degrees `0` and `2` alone, in each of two degrees. -/
theorem khComplex_hopf (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (0 : ℤ)), (0, 2), (2, 4), (2, 6)] → Nonempty
      ((khComplex closed_plat (plat [1, 1]) (wordAct_plat _) hopfSame k).homology h ≃+ ℤ)) ∧
    ((h, k) ∉ [((0 : ℤ), (0 : ℤ)), (0, 2), (2, 4), (2, 6)] →
      IsZero ((khComplex closed_plat (plat [1, 1]) (wordAct_plat _) hopfSame k).homology h)) :=
  hopf_homology h k

/-- Value. With one component reversed, the Hopf link has two negative crossings, and the homology
of its complex lies in the opposite degrees. -/
theorem khComplex_hopf_opposite (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (0 : ℤ)), (0, -2), (-2, -4), (-2, -6)] → Nonempty
      ((khComplex closed_plat (plat [1, 1]) (wordAct_plat _) hopfOpposite k).homology h ≃+ ℤ)) ∧
    ((h, k) ∉ [((0 : ℤ), (0 : ℤ)), (0, -2), (-2, -4), (-2, -6)] →
      IsZero ((khComplex closed_plat (plat [1, 1]) (wordAct_plat _) hopfOpposite k).homology h)) :=
  hopf_opposite_homology h k

/-- Value. The complex of the trefoil with three positive crossings has torsion in its homology, in
the homological degree `3` and the degree `7`. -/
theorem khComplex_trefoil (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (1 : ℤ)), (0, 3), (2, 5), (3, 9)] → Nonempty
      ((khComplex closed_plat (plat [1, 1, 1]) (wordAct_plat _) trefoilSame k).homology h ≃+ ℤ)) ∧
    ((h, k) = (3, 7) → Nonempty
      ((khComplex closed_plat (plat [1, 1, 1]) (wordAct_plat _) trefoilSame k).homology h ≃+
        ZMod 2)) ∧
    ((h, k) ∉ [((0 : ℤ), (1 : ℤ)), (0, 3), (2, 5), (3, 9), (3, 7)] → IsZero
      ((khComplex closed_plat (plat [1, 1, 1]) (wordAct_plat _) trefoilSame k).homology h)) :=
  trefoil_homology h k

end

end FoamCat.Sl2.LinkHomologySanity

/-! ### The signs of the letters -/

namespace Supplements.LinkHomologySanity

open CategoryTheory Limits FoamCat.Sl2 FoamCat.Sl2.LinkHomologySanity

/-- Sign. Between uprights labelled `1` the letter `crossing (e, i)` draws a positive crossing for
`e = 1` and a negative one for `e = -1`, at every place `i`. -/
theorem crossing_letter (e : ℤˣ) :
    let c : Diagram.Elementary := if e = 1 then .crossPos else .crossNeg
    linkRows (some ![1, 1, 1, 1]) [.crossing ((e, 0) : Step 4)] = [[c, .id, .id]] ∧
      linkRows (some ![1, 1, 1, 1]) [.crossing ((e, 1) : Step 4)] = [[.id, c, .id]] ∧
      linkRows (some ![1, 1, 1, 1]) [.crossing ((e, 2) : Step 4)] = [[.id, .id, c]] := by
  revert e
  decide

/-- Sign. Where the strands run the same way the crossings of `T` are positive and those of `T⁻¹`
are negative; where they run opposite ways those of `T` are negative. -/
theorem writhe_letters :
    (linkDiagram ![2, 0, 2, 0] (plat [1, 1])).writhe hopfSame = 2 ∧
      (linkDiagram ![2, 0, 2, 0] (plat [-1, -1])).writhe hopfInverse = -2 ∧
      (linkDiagram ![2, 0, 2, 0] (plat [1, 1])).writhe hopfOpposite = -2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Value. Two letters `T⁻¹` in the place of two letters `T`, with the strands running the same way,
give the Hopf link with two negative crossings: the bidegrees are the opposite ones. -/
theorem hopf_inverse_homology (h k : ℤ) :
    ((h, k) ∈ [((0 : ℤ), (0 : ℤ)), (0, -2), (-2, -4), (-2, -6)] →
      Nonempty (linkHomology closed_plat (plat [-1, -1]) (wordAct_plat _) hopfInverse h k ≃+
        ℤ)) ∧
    ((h, k) ∉ [((0 : ℤ), (0 : ℤ)), (0, -2), (-2, -4), (-2, -6)] →
      IsZero (linkHomology closed_plat (plat [-1, -1]) (wordAct_plat _) hopfInverse h k)) := by
  obtain ⟨-, ⟨e⟩⟩ := turned_crossings h k
  obtain ⟨hv, hz⟩ := hopf_opposite_homology h k
  exact ⟨fun hk => (hv hk).map e.symm.trans, fun hk => (hz hk).of_iso e.symm.toAddCommGrpIso⟩

end Supplements.LinkHomologySanity
