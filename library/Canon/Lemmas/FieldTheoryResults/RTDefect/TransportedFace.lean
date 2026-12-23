/-
Faces carried into a larger surface.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.AnnulusFace

/-!
# Faces carried into a larger surface

A face of a closed set whose closure is carried regularly into a space, its frontier into a closed
set which it avoids itself, is carried onto a face of that set.  So the faces in an annulus of a
closed set which holds both rims and is connected there are planes.

## Main results

* `FieldTheoryResults.RTDefect.nonempty_homeomorph_face_image`: faces which are carried along.
* `FieldTheoryResults.RTDefect.nonempty_homeomorph_bandFace`: faces in an annulus.
-/

open Set Metric Topology Function

namespace FieldTheoryResults.RTDefect

variable {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y] [T2Space Y]

/-- **A face whose closure is carried regularly is carried onto a face.** -/
theorem nonempty_homeomorph_face_image [LocallyConnectedSpace P] {φ : P → Y} {S O : Set P}
    {T : Set Y} (hS : IsClosed S) {x : P} (hx : x ∉ S)
    (hCO : connectedComponentIn Sᶜ x ⊆ O) (hinj : InjOn φ O)
    (hopen : ∀ U ⊆ O, IsOpen U → IsOpen (φ '' U))
    (hcpt : IsCompact (closure (connectedComponentIn Sᶜ x)))
    (hcont : ContinuousOn φ (closure (connectedComponentIn Sᶜ x)))
    (hin : ∀ z ∈ connectedComponentIn Sᶜ x, φ z ∉ T)
    (hfr : ∀ z ∈ closure (connectedComponentIn Sᶜ x), z ∈ S → φ z ∈ T) :
    Nonempty (connectedComponentIn Tᶜ (φ x) ≃ₜ connectedComponentIn Sᶜ x) := by
  set K := connectedComponentIn Sᶜ x
  have hKo : IsOpen K := hS.isOpen_compl.connectedComponentIn
  have hxK : x ∈ K := mem_connectedComponentIn hx
  have hKpre : IsPreconnected K := isPreconnected_connectedComponentIn
  have hcl : ∀ z ∈ closure K, z ∉ S → z ∈ K := fun z hz hzS => by
    obtain ⟨w, hw, hwK⟩ := mem_closure_iff.1 hz _ hS.isOpen_compl.connectedComponentIn
      (mem_connectedComponentIn hzS)
    show z ∈ connectedComponentIn Sᶜ x
    rw [connectedComponentIn_eq hwK, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzS
  have himg : connectedComponentIn Tᶜ (φ x) = φ '' K := by
    refine Subset.antisymm (fun y hy => ?_) ?_
    · by_contra hne
      have hV : IsOpen (φ '' closure K)ᶜ := (hcpt.image_of_continuousOn hcont).isClosed.isOpen_compl
      have hfr' : ∀ w ∈ connectedComponentIn Tᶜ (φ x), w ∈ φ '' closure K → w ∈ φ '' K := by
        rintro _ hw ⟨z, hz, rfl⟩
        exact mem_image_of_mem _ (hcl z hz fun hzS =>
          connectedComponentIn_subset _ _ hw (hfr z hz hzS))
      obtain ⟨_, -, ⟨z, hz, rfl⟩, hw'⟩ := isPreconnected_connectedComponentIn (φ '' K)
        (φ '' closure K)ᶜ (hopen K hCO hKo) hV
        (fun w hw => (em (w ∈ φ '' closure K)).imp (hfr' w hw) id)
        ⟨φ x, mem_connectedComponentIn (hin x hxK), mem_image_of_mem _ hxK⟩
        ⟨y, hy, fun hy' => hne (hfr' y hy hy')⟩
      exact hw' (mem_image_of_mem _ (subset_closure hz))
    · exact (hKpre.image φ (hcont.mono subset_closure)).subset_connectedComponentIn
        (mem_image_of_mem _ hxK) (by rintro _ ⟨z, hz, rfl⟩; exact hin z hz)
  have he : IsEmbedding (K.domRestrict φ) := by
    refine (IsOpenEmbedding.of_continuous_injective_isOpenMap
      (hcont.mono subset_closure).domRestrict (fun a b h => Subtype.ext
        (hinj (hCO a.2) (hCO b.2) h)) fun U hU => ?_).isEmbedding
    rw [show K.domRestrict φ '' U = φ '' (Subtype.val '' U) from (image_image φ Subtype.val U).symm]
    exact hopen _ ((Subtype.coe_image_subset _ _).trans hCO)
      (hKo.isOpenEmbedding_subtypeVal.isOpenMap U hU)
  exact ⟨((Homeomorph.setCongr (himg.trans (Set.range_domRestrict φ K).symm)).trans
    he.toHomeomorph.symm)⟩

/-- **Faces in an annulus carried into a space are planes.** -/
theorem nonempty_homeomorph_bandFace {e : ℝ × Circle → Y} {a b : ℝ} (hab : a < b) {T : Set Y}
    (hT : IsClosed T) (hc : ContinuousOn e (Icc a b ×ˢ univ))
    (hinj : InjOn e (Icc a b ×ˢ univ)) (hopen : IsOpen (e '' (Ioo a b ×ˢ univ)))
    (hrim : ∀ t z, t = a ∨ t = b → e (t, z) ∈ T)
    (hconn : IsPreconnected (T ∩ e '' (Icc a b ×ˢ univ))) {q : ℝ × Circle}
    (hq : q ∈ Ioo a b ×ˢ (univ : Set Circle)) (hqT : e q ∉ T) :
    Nonempty (connectedComponentIn Tᶜ (e q) ≃ₜ ℝ × ℝ) := by
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  set Bs : Set (ℝ × Circle) := Icc a b ×ˢ univ
  have hBs : IsCompact Bs := isCompact_Icc.prod isCompact_univ
  set Br := {p | p ∈ Bs ∧ e p ∈ T}
  have hBrc : IsClosed Br := hc.preimage_isClosed_of_isClosed hBs.isClosed hT
  have hBr : IsCompact Br := hBs.of_isClosed_subset hBrc fun p hp => hp.1
  have hBrp : IsPreconnected Br := by
    have : CompactSpace Bs := isCompact_iff_compactSpace.1 hBs
    have hemb : IsClosedEmbedding (Bs.domRestrict e) :=
      hc.domRestrict.isClosedEmbedding fun p p' h => Subtype.ext (hinj p.2 p'.2 h)
    have := hconn.preimage_of_isClosedMap hemb.injective hemb.isClosedMap (by
      rintro _ ⟨-, p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩)
    convert this.image Subtype.val continuous_subtype_val.continuousOn using 1
    ext p
    constructor
    · rintro ⟨hp, hpT⟩
      exact ⟨⟨p, hp⟩, ⟨hpT, mem_image_of_mem _ hp⟩, rfl⟩
    · rintro ⟨⟨p, hp⟩, ⟨hpT, -⟩, rfl⟩
      exact ⟨hp, hpT⟩
  set O : Set (ℝ × Circle) := Ioo a b ×ˢ univ
  have hOB : O ⊆ Bs := prod_mono Ioo_subset_Icc_self Subset.rfl
  set S : Set (ℝ × Circle) := Oᶜ ∪ Br
  have hS : IsClosed S := (isOpen_Ioo.prod isOpen_univ).isClosed_compl.union hBrc
  have hSc : Sᶜ = O \ Br := by simp [S, sdiff_eq]
  have hqS : q ∉ S := fun h => h.elim (fun h => h hq) fun h => hqT h.2
  have hCO : connectedComponentIn Sᶜ q ⊆ O := fun p hp => by
    by_contra h
    exact connectedComponentIn_subset _ _ hp (Or.inl h)
  have hclB : closure (connectedComponentIn Sᶜ q) ⊆ Bs :=
    closure_minimal (hCO.trans hOB) hBs.isClosed
  have hO' : ∀ U ⊆ O, IsOpen U → IsOpen (e '' U) := fun U hU hUo => by
    rw [show e '' U = e '' O ∩ (e '' (Bs \ U))ᶜ from Set.ext fun y => ⟨?_, ?_⟩]
    · exact hopen.inter ((hBs.diff hUo).image_of_continuousOn
        (hc.mono sdiff_subset)).isClosed.isOpen_compl
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem _ (hU hp), fun ⟨p', hp', h⟩ =>
        hp'.2 (hinj hp'.1 (hOB (hU hp)) h ▸ hp)⟩
    · rintro ⟨⟨p, hp, rfl⟩, hn⟩
      exact mem_image_of_mem _ (by
        by_contra h
        exact hn (mem_image_of_mem _ ⟨hOB hp, h⟩))
  have hfr : ∀ z ∈ closure (connectedComponentIn Sᶜ q), z ∈ S → e z ∈ T := fun z hz hzS => by
    rcases hzS with h | h
    · obtain ⟨⟨h1, h2⟩, -⟩ := hclB hz
      refine hrim z.1 z.2 ?_
      by_contra! hne
      exact h ⟨⟨h1.lt_of_ne hne.1.symm, h2.lt_of_ne hne.2⟩, trivial⟩
    · exact h.2
  obtain ⟨h1⟩ := nonempty_homeomorph_face_image (T := T) hS hqS hCO (hinj.mono hOB) hO'
    (hBs.of_isClosed_subset isClosed_closure hclB) (hc.mono hclB)
    (fun z hz hzT => connectedComponentIn_subset _ _ hz (Or.inr ⟨hOB (hCO hz), hzT⟩)) hfr
  obtain ⟨h2⟩ := nonempty_homeomorph_annulusFace hBr hBrp
    ⟨1, ⟨left_mem_Icc.2 hab.le, trivial⟩, hrim a 1 (Or.inl rfl)⟩
    ⟨1, ⟨right_mem_Icc.2 hab.le, trivial⟩, hrim b 1 (Or.inr rfl)⟩
    (show q ∈ (Ioo a b ×ˢ (univ : Set Circle)) \ Br from ⟨hq, fun h => hqT h.2⟩)
  rw [hSc] at h1
  exact ⟨h1.trans h2⟩

end FieldTheoryResults.RTDefect
