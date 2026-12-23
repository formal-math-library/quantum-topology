/-
The probe pairing of the standard handlebody with its mirror image.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.ClearChart
import Canon.Bridge.Proofs.GilmerMasbaum.MeridianLinks
import Canon.Bridge.Proofs.GilmerMasbaum.PetalReflect
import Canon.Bridge.Proofs.GilmerMasbaum.VLinks
import Canon.Other.Proofs.Lemmas.Skein.Threading.Coloured
import Canon.Other.Proofs.Lemmas.Skein.Tubular.CopiesOfCopies
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalProbes

/-!
# The probe pairing with the mirror image

A vector of the standard handlebody and the mirror image of another, with a polynomial on the
meridians of the boxes over the holes, have a bracket in space.  This is a bilinear form on the
state space.  On petal vectors it is the closure trace round the band, and on links coloured by
powers of `v` it is integral when the polynomial is a combination of these powers.

## Main results

* `Canon.BHMVPlanar.exists_linkPairing`: the form, on links;
* `Canon.BHMVPlanar.exists_mirrorPairing`: the form, on petal vectors.
-/

noncomputable section

open Set Function Polynomial CategoryTheory Bundle TopologicalSpace
open Canon.PlanarMatching (petalSize petalMatching)
open Canon.Skein (IsPositiveEmbedding modelBox)
open Canon.Skein.LineKink (Space framed)
open Canon.Skein.Encircling (planarLift loopedRow meridianAt rootPoly)
open Canon.Skein.SpaceBracket (spaceBracket)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

variable {g : ℕ} {A : ℂˣ}

/-- A map into space preserving orientation preserves it as a map into an open part. -/
lemma isOrientationPreserving_codRestrict {genera : List ℕ}
    {f : standardHandlebodyUnion genera → Space} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (ho : IsOrientationPreserving (standardHandlebodyOrientation genera) (standardOrientation 3) f)
    (U : Opens Space) (hU : ∀ x, f x ∈ U) :
    IsOrientationPreserving (standardHandlebodyOrientation genera)
      ((standardOrientation 3).restrict U) fun x => (⟨f x, hU x⟩ : U) := fun x =>
  PreservesOrientationAt.of_comp_left (g := Subtype.val) (o'' := standardOrientation 3)
    ((standardOrientation 3).isOrientationPreserving_restrict U _) (ho x)
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (((ContMDiff.subtypeVal_comp_iff _ fun y => (⟨f y, hU y⟩ : U)).1 hf).mdifferentiableAt
      (by simp))

section Links

variable {F F' : Space → Space} (hF : ContMDiff (𝓡 3) (𝓡 3) ∞ F) (hl : LeftInverse F' F)
  (hFo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3) F)

/-- A link of the handlebody moved by a map of space. -/
def movedLink (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) : FramedLink (𝓡 3) Space :=
  (inSpace L).map hF hl.injective hFo.injective_mfderiv

lemma image_movedLink_subset (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    (movedLink hF hl hFo L).image ⊆ F '' (standardHandlebodyUnion [g] : Set Space) := by
  rw [movedLink, FramedLink.image_map]
  exact image_mono (image_inSpace_subset L)

/-- Links in two copies of the handlebody and one in an open set apart from both unite
trilinearly. -/
theorem exists_tripleUnion (A : ℂˣ) (hF' : ContMDiff (𝓡 3) (𝓡 3) ∞ F') (hr : RightInverse F' F)
    (hFH : ∀ p ∈ standardHandlebodyUnion [g], F p ∉ standardHandlebodyUnion [g]) (V : Opens Space)
    (hV : ∀ x ∈ V, x ∉ standardHandlebodyUnion [g] ∧
      x ∉ F '' (standardHandlebodyUnion [g] : Set Space)) :
    ∃ T : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
        SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
          SkeinModule ((standardOrientation 3).restrict V) ℂ A →ₗ[ℂ]
            SkeinModule (standardOrientation 3) ℂ A,
      (∀ L L' (K : FramedLink (𝓡 3) V) (Z : FramedLink (𝓡 3) Space),
        Z.support = (inSpace L).support ∪ (movedLink hF hl hFo L').support ∪ K.mapVal.support →
        T (SkeinModule.mk _ ℂ A L) (SkeinModule.mk _ ℂ A L') (SkeinModule.mk _ ℂ A K) =
          SkeinModule.mk (standardOrientation 3) ℂ A Z) ∧
      ∀ (p : ℂ[X]) (L L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
        (j : Fin L.numComponents → ℕ) (j' : Fin L'.numComponents → ℕ)
        (K : FramedLink (𝓡 3) V) (k : Fin K.numComponents → ℕ),
        ∃ (Z : FramedLink (𝓡 3) Space) (i : Fin Z.numComponents → ℕ),
          T (SkeinModule.threadEach _ A L fun c => p ^ j c)
              (SkeinModule.threadEach _ A L' fun c => p ^ j' c)
              (SkeinModule.threadEach _ A K fun c => p ^ k c) =
            SkeinModule.threadEach (standardOrientation 3) A Z fun c => p ^ i c := by
  set H := standardHandlebodyUnion [g]
  let U : Opens Space := H ⊔ ⟨F' ⁻¹' (H : Set Space), H.isOpen.preimage hF'.continuous⟩
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : H → Space) := contMDiff_subtype_val
  have hvalo := isOrientationPreserving_standardHandlebodyOrientation [g]
  have hFv : ContMDiff (𝓡 3) (𝓡 3) ∞ (F ∘ (Subtype.val : H → Space)) := hF.comp hval
  have hFvo : IsOrientationPreserving (standardHandlebodyOrientation [g]) (standardOrientation 3)
      (F ∘ (Subtype.val : H → Space)) :=
    hFo.comp hvalo (hF.mdifferentiable (by simp)) (hval.mdifferentiable (by simp))
  have hfmem : ∀ x : H, (x : Space) ∈ U := fun x => Or.inl x.2
  have hgmem : ∀ x : H, (F ∘ Subtype.val) x ∈ U := fun x => Or.inr (by
    show F' (F x) ∈ (H : Set Space)
    rw [hl]
    exact x.2)
  let fU : H → U := fun x => ⟨_, hfmem x⟩
  let gU : H → U := fun x => ⟨_, hgmem x⟩
  have hfs : ContMDiff (𝓡 3) (𝓡 3) ∞ fU := (ContMDiff.subtypeVal_comp_iff _ fU).1 hval
  have hgs : ContMDiff (𝓡 3) (𝓡 3) ∞ gU := (ContMDiff.subtypeVal_comp_iff _ gU).1 hFv
  have hfi : Injective fU := fun a b h => Subtype.ext (congrArg (fun z : U => (z : Space)) h)
  have hgi : Injective gU := fun a b h =>
    Subtype.ext (hl.injective (congrArg (fun z : U => (z : Space)) h))
  have hfo := isOrientationPreserving_codRestrict hval hvalo U hfmem
  have hgo := isOrientationPreserving_codRestrict hFv hFvo U hgmem
  have hfg : Disjoint (range fU) (range gU) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    have e : F (b : Space) = (a : Space) := congrArg (fun z : U => (z : Space)) h
    refine hFH _ b.2 ?_
    rw [e]
    exact a.2
  have hUV : Disjoint (range (Subtype.val : U → Space)) (range (Subtype.val : V → Space)) := by
    rw [Subtype.range_coe, Subtype.range_coe, Set.disjoint_left]
    rintro x (hx | hx) hx'
    · exact (hV x hx').1 hx
    · exact (hV x hx').2 ⟨F' x, hx, hr x⟩
  have hUo := (standardOrientation 3).isOrientationPreserving_restrict U
  have hVo := (standardOrientation 3).isOrientationPreserving_restrict V
  refine ⟨(SkeinModule.union₂ ℂ A hfs hfi hfo hgs hgi hgo hfg).compr₂
    (SkeinModule.union₂ ℂ A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hUo
      (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hVo hUV), fun L L' K Z hZ => ?_,
    fun p L L' j j' K k => ?_⟩
  · rw [LinearMap.compr₂_apply, SkeinModule.union₂_mk, SkeinModule.union₂_mk]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
    simp only [hZ, movedLink, inSpace, FramedLink.support_map, FramedLink.support_union,
      image_union, image_image]
    refine congrArg (· ∪ _) (congrArg₂ (· ∪ ·) (image_congr fun z _ => ?_)
      (image_congr fun z _ => ?_))
    · rw [← tangentMap_comp_at z ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hfs.mdifferentiableAt (by simp))]
      rfl
    · rw [← tangentMap_comp_at z ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hgs.mdifferentiableAt (by simp)), ← tangentMap_comp_at z
        (hF.mdifferentiableAt (by simp)) (hval.mdifferentiableAt (by simp))]
      rfl
  · have hd₁ : Disjoint (L.map hfs hfi hfo.injective_mfderiv).image
        (L'.map hgs hgi hgo.injective_mfderiv).image := by
      rw [FramedLink.image_map, FramedLink.image_map]
      exact hfg.mono (image_subset_range _ _) (image_subset_range _ _)
    set W := (L.map hfs hfi hfo.injective_mfderiv).union (L'.map hgs hgi hgo.injective_mfderiv) hd₁
    have hd₂ : Disjoint (W.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        hUo.injective_mfderiv).image K.mapVal.image := by
      rw [FramedLink.mapVal, FramedLink.image_map, FramedLink.image_map]
      exact hUV.mono (image_subset_range _ _) (image_subset_range _ _)
    refine ⟨(W.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      hUo.injective_mfderiv).union K.mapVal hd₂, Fin.append (Fin.append j j') k, ?_⟩
    rw [LinearMap.compr₂_apply, ← SkeinModule.threadEach_union_map L L' _ _ hfs hfi hfo hgs hgi
      hgo hfg hd₁]
    refine (SkeinModule.threadEach_union_map W K _ _ (contMDiff_subtype_val (n := ∞))
      Subtype.val_injective hUo (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hVo hUV
      hd₂).symm.trans (congrArg (SkeinModule.threadEach _ A _) (funext fun i => ?_))
    induction i using Fin.addCases with
    | left i =>
      erw [Fin.append_left, Fin.append_left]
      induction i using Fin.addCases with
      | left i => erw [Fin.append_left, Fin.append_left]
      | right i => erw [Fin.append_right, Fin.append_right]
    | right i => erw [Fin.append_right, Fin.append_right]

section Radical

variable (hF' : ContMDiff (𝓡 3) (𝓡 3) ∞ F') (hr : RightInverse F' F)
  (hFH : ∀ p ∈ standardHandlebodyUnion [g], F p ∉ standardHandlebodyUnion [g]) {V : Opens Space}
  (hV : ∀ x ∈ V, x ∉ standardHandlebodyUnion [g] ∧
    x ∉ F '' (standardHandlebodyUnion [g] : Set Space))
  {T : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
    SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
      SkeinModule ((standardOrientation 3).restrict V) ℂ A →ₗ[ℂ]
        SkeinModule (standardOrientation 3) ℂ A}
  (hT : ∀ L L' (K : FramedLink (𝓡 3) V) (Z : FramedLink (𝓡 3) Space),
    Z.support = (inSpace L).support ∪ (movedLink hF hl hFo L').support ∪ K.mapVal.support →
    T (SkeinModule.mk _ ℂ A L) (SkeinModule.mk _ ℂ A L') (SkeinModule.mk _ ℂ A K) =
      SkeinModule.mk (standardOrientation 3) ℂ A Z)

include hV in
lemma disjoint_mapVal (K : FramedLink (𝓡 3) V) :
    Disjoint K.mapVal.image (standardHandlebodyUnion [g] : Set Space) ∧
      Disjoint K.mapVal.image (F '' (standardHandlebodyUnion [g] : Set Space)) := by
  have h : K.mapVal.image ⊆ (V : Set Space) := by
    rw [FramedLink.mapVal, FramedLink.image_map]
    exact (image_subset_range _ _).trans_eq Subtype.range_coe
  exact ⟨Set.disjoint_left.2 fun x hx => (hV x (h hx)).1,
    Set.disjoint_left.2 fun x hx => (hV x (h hx)).2⟩

include hFH in
lemma disjoint_image_self :
    Disjoint (standardHandlebodyUnion [g] : Set Space)
      (F '' (standardHandlebodyUnion [g] : Set Space)) :=
  Set.disjoint_left.2 fun _ hx ⟨y, hy, e⟩ => hFH y hy (e.symm ▸ hx)

include hFH hV hT in
/-- The radical unites to zero in the first slot. -/
lemma tripleUnion_left_eq_zero {x}
    (hx : x ∈ pairingRadical ℂ A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g])) : T x = 0 := by
  refine SkeinModule.hom_ext fun L' => SkeinModule.hom_ext fun K => ?_
  have hC : Disjoint (movedLink hF hl hFo L').image K.mapVal.image :=
    ((disjoint_mapVal hV K).2.mono_right (image_movedLink_subset hF hl hFo L')).symm
  have hC' : Disjoint ((movedLink hF hl hFo L').union K.mapVal hC).image
      (range (Subtype.val : standardHandlebodyUnion [g] → Space)) := by
    rw [FramedLink.image_union, disjoint_union_left]
    exact ⟨(disjoint_image_self hFH).symm.mono (image_movedLink_subset hF hl hFo L')
      Subtype.range_coe.le, (disjoint_mapVal hV K).1.mono_right Subtype.range_coe.le⟩
  refine Eq.trans ?_ (mem_pairingRadical.1 hx _ hC')
  refine LinearMap.congr_fun (f := ((T.flip (SkeinModule.mk _ ℂ A L')).flip
    (SkeinModule.mk _ ℂ A K))) (SkeinModule.hom_ext fun L => ?_) x
  rw [SkeinModule.unionMap_mk]
  exact hT L L' K _ (by rw [FramedLink.support_union, FramedLink.support_union, inSpace,
    union_assoc])

include hF' hr hFH hV hT in
/-- The radical unites to zero in the second slot. -/
lemma tripleUnion_right_eq_zero {y}
    (hy : y ∈ pairingRadical ℂ A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation [g])) : T.flip y = 0 := by
  refine SkeinModule.hom_ext fun L => SkeinModule.hom_ext fun K => ?_
  have hC : Disjoint (inSpace L).image K.mapVal.image :=
    ((disjoint_mapVal hV K).1.mono_right (image_inSpace_subset L)).symm
  have hC' : Disjoint ((inSpace L).union K.mapVal hC).image
      (range (F ∘ (Subtype.val : standardHandlebodyUnion [g] → Space))) := by
    rw [FramedLink.image_union, disjoint_union_left, range_comp]
    exact ⟨(disjoint_image_self hFH).mono (image_inSpace_subset L)
      (image_mono Subtype.range_coe.le),
      (disjoint_mapVal hV K).2.mono_right (image_mono Subtype.range_coe.le)⟩
  refine Eq.trans ?_ (unionMap_eq_zero_of_mem_pairingRadical hF hF' hl hr hFo rfl
    (hF.comp contMDiff_subtype_val) (hl.injective.comp Subtype.val_injective)
    (hFo.comp (isOrientationPreserving_standardHandlebodyOrientation [g])
      (hF.mdifferentiable (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))) _ hC' hy)
  refine LinearMap.congr_fun (f := (T (SkeinModule.mk _ ℂ A L)).flip (SkeinModule.mk _ ℂ A K))
    (SkeinModule.hom_ext fun L' => ?_) y
  rw [SkeinModule.unionMap_mk]
  refine hT L L' K _ ?_
  rw [FramedLink.support_union, FramedLink.support_union, union_left_comm, ← union_assoc,
    movedLink, inSpace, inSpace, FramedLink.support_map, FramedLink.support_map,
    FramedLink.support_map, FramedLink.support_map, FramedLink.support_map, image_image]
  exact congrArg (· ∪ _) (congrArg (_ ∪ ·) (image_congr fun z _ => tangentMap_comp_at z
    (hF.mdifferentiableAt (by simp)) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt
      (by simp))))

end Radical

variable {φ : Fin g → Space → Space} (hφ : ∀ j, IsPositiveEmbedding (standardOrientation 3) (φ j))
  (hd : Pairwise fun j k => Disjoint (φ j '' meridianShell) (φ k '' meridianShell))

/-- Two links and the threaded meridians unite to the combination of the radial meridians. -/
lemma exists_tripleUnion_meridians (hFH : ∀ p ∈ standardHandlebodyUnion [g],
      F p ∉ standardHandlebodyUnion [g])
    (hV : ∀ x ∈ shells hφ, x ∉ standardHandlebodyUnion [g] ∧
      x ∉ F '' (standardHandlebodyUnion [g] : Set Space))
    {T : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
      SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
        SkeinModule ((standardOrientation 3).restrict (shells hφ)) ℂ A →ₗ[ℂ]
          SkeinModule (standardOrientation 3) ℂ A}
    (hT : ∀ L L' (K : FramedLink (𝓡 3) (shells hφ)) (Z : FramedLink (𝓡 3) Space),
      Z.support = (inSpace L).support ∪ (movedLink hF hl hFo L').support ∪ K.mapVal.support →
      T (SkeinModule.mk _ ℂ A L) (SkeinModule.mk _ ℂ A L') (SkeinModule.mk _ ℂ A K) =
        SkeinModule.mk (standardOrientation 3) ℂ A Z)
    (q : ℂ[X]) (L L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) :
    ∃ Z : (Fin g → Fin (q.natDegree + 1)) → FramedLink (𝓡 3) Space,
      (∀ jv, (Z jv).support = (inSpace L).support ∪
        tangentMap (𝓡 3) (𝓡 3) F '' (inSpace L').support ∪
          ⋃ j, ⋃ t ∈ circleLevels (jv j : ℕ), framed (𝓡 3) (φ j) '' meridianAt t) ∧
      T (SkeinModule.mk _ ℂ A L) (SkeinModule.mk _ ℂ A L')
          (SkeinModule.threadEach ((standardOrientation 3).restrict (shells hφ)) A
            (meridianLink hφ hd) fun _ => q) =
        ∑ jv, (∏ j, q.coeff (jv j : ℕ)) •
          SkeinModule.mk (standardOrientation 3) ℂ A (Z jv) := by
  choose Ka Kr hKa hKrV hKr hiso using fun jv : Fin g → Fin (q.natDegree + 1) =>
    exists_meridianCopies hφ hd fun j => (jv j : ℕ)
  have hdF : Disjoint (inSpace L).image (movedLink hF hl hFo L').image :=
    (disjoint_image_self hFH).mono (image_inSpace_subset L) (image_movedLink_subset hF hl hFo L')
  set W := (inSpace L).union (movedLink hF hl hFo L') hdF
  have hW : Disjoint W.image (shells hφ : Set Space) := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rw [FramedLink.image_union] at hz
    rcases hz with hz | hz
    exacts [(hV z hz').1 (image_inSpace_subset L hz),
      (hV z hz').2 (image_movedLink_subset hF hl hFo L' hz)]
  refine ⟨fun jv => W.union (Kr jv) (hW.mono_right (hKrV jv)), fun jv => ?_, ?_⟩
  · simp only [W, FramedLink.support_union, hKr, movedLink, inSpace, FramedLink.support_map]
  rw [SkeinModule.threadEach_eq_sum_of_subset (meridianLink hφ hd) (fun _ => q)
    (s := fun _ => Finset.range (q.natDegree + 1)) (fun _ n hn => Finset.mem_range_succ_iff.2
      (le_natDegree_of_mem_supp n hn)), map_sum]
  refine Finset.sum_bij' (fun i hi => fun j => ⟨i j,
      Finset.mem_range.1 (Fintype.mem_piFinset.1 hi j)⟩) (fun jv _ j => (jv j : ℕ))
    (fun _ _ => Finset.mem_univ _)
    (fun jv _ => Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (jv j).2)
    (fun _ _ => rfl) (fun _ _ => rfl) fun i hi => ?_
  rw [map_smul]
  refine congrArg₂ (· • ·) rfl ?_
  set jv : Fin g → Fin (q.natDegree + 1) :=
    fun j => ⟨i j, Finset.mem_range.1 (Fintype.mem_piFinset.1 hi j)⟩
  rw [SkeinModule.mk_eq_mk_of_isIsotopic
    (((meridianLink hφ hd).isParallelCopies_parallel i).isIsotopic (hKa jv))]
  have hWa : Disjoint W.image (Ka jv).mapVal.image := hW.mono_right (by
    rw [FramedLink.mapVal, FramedLink.image_map]
    exact (image_subset_range _ _).trans_eq Subtype.range_coe)
  exact (hT L L' (Ka jv) (W.union (Ka jv).mapVal hWa) (by
    rw [FramedLink.support_union, FramedLink.support_union])).trans
    (SkeinModule.mk_eq_mk_of_isIsotopic (hiso jv W hWa _ hW))

/-- The bracket of links coloured by powers of `v` with meridians coloured by a combination of
them is in a subring that holds these brackets. -/
lemma spaceBracket_tripleUnion_mem {V : Opens Space}
    {T : SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
      SkeinModule (standardHandlebodyOrientation [g]) ℂ A →ₗ[ℂ]
        SkeinModule ((standardOrientation 3).restrict V) ℂ A →ₗ[ℂ]
          SkeinModule (standardOrientation 3) ℂ A}
    (hT : ∀ (p : ℂ[X]) (L L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
      (j : Fin L.numComponents → ℕ) (j' : Fin L'.numComponents → ℕ)
      (K : FramedLink (𝓡 3) V) (k : Fin K.numComponents → ℕ),
      ∃ (Z : FramedLink (𝓡 3) Space) (i : Fin Z.numComponents → ℕ),
        T (SkeinModule.threadEach _ A L fun c => p ^ j c)
            (SkeinModule.threadEach _ A L' fun c => p ^ j' c)
            (SkeinModule.threadEach _ A K fun c => p ^ k c) =
          SkeinModule.threadEach (standardOrientation 3) A Z fun c => p ^ i c)
    {O : Subring ℂ}
    (hO : ∀ (L : FramedLink (𝓡 3) Space) (j : Fin L.numComponents → ℕ),
      spaceBracket A (SkeinModule.threadEach (standardOrientation 3) A L
        fun c => vColour A ^ j c) ∈ O)
    {q : ℂ[X]} (hq : q ∈ Submodule.span O (range fun j : ℕ => vColour A ^ j))
    (K : FramedLink (𝓡 3) V) (L L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
    (j : Fin L.numComponents → ℕ) (j' : Fin L'.numComponents → ℕ) :
    spaceBracket A (T (SkeinModule.threadEach _ A L fun c => vColour A ^ j c)
      (SkeinModule.threadEach _ A L' fun c => vColour A ^ j' c)
      (SkeinModule.threadEach _ A K fun _ => q)) ∈ O := by
  obtain ⟨w, hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hq
  have hc : (SkeinModule.threadEach ((standardOrientation 3).restrict V) A K fun _ => q) =
      ∑ k : Fin K.numComponents → w.support, (∏ j, (w (k j) : ℂ)) •
        SkeinModule.threadEach ((standardOrientation 3).restrict V) A K
          fun j => vColour A ^ (k j : ℕ) := by
    rw [← SkeinModule.threadEach_sum K (fun _ (a : w.support) => (w a : ℂ))
      fun _ (a : w.support) => vColour A ^ (a : ℕ)]
    refine congrArg (SkeinModule.threadEach _ A _) (funext fun _ => ?_)
    rw [Finset.sum_coe_sort w.support fun a => (w a : ℂ) • vColour A ^ a, ← hw]
    rfl
  rw [hc, map_sum, map_sum]
  refine sum_mem fun k _ => ?_
  rw [map_smul, map_smul, smul_eq_mul]
  refine mul_mem (prod_mem fun i _ => (w (k i)).2) ?_
  obtain ⟨Z, i, hZ⟩ := hT (vColour A) L L' j j' K fun i => (k i : ℕ)
  rw [hZ]
  exact hO Z i

include hF hl hFo in
/-- Pairs of links of the handlebody, the second moved by `F`, with a polynomial on the meridians
of the shells, give a bilinear form of the state space. -/
theorem exists_linkPairing (A : ℂˣ) (hF' : ContMDiff (𝓡 3) (𝓡 3) ∞ F') (hr : RightInverse F' F)
    (hFH : ∀ p ∈ standardHandlebodyUnion [g], F p ∉ standardHandlebodyUnion [g])
    {φ : Fin g → Space → Space} (hφ : ∀ j, IsPositiveEmbedding (standardOrientation 3) (φ j))
    (hd : Pairwise fun j k => Disjoint (φ j '' meridianShell) (φ k '' meridianShell))
    (hsep : ∀ j, ∀ p ∈ meridianShell, φ j p ∉ standardHandlebodyUnion [g] ∧
      φ j p ∉ F '' (standardHandlebodyUnion [g] : Set Space)) (q : ℂ[X]) :
    ∃ Φ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ,
      (∀ L L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
        ∃ Z : (Fin g → Fin (q.natDegree + 1)) → FramedLink (𝓡 3) Space,
          (∀ jv, (Z jv).support = (inSpace L).support ∪
            tangentMap (𝓡 3) (𝓡 3) F '' (inSpace L').support ∪
              ⋃ j, ⋃ t ∈ circleLevels (jv j : ℕ), framed (𝓡 3) (φ j) '' meridianAt t) ∧
          Φ (bhmvStateSpace.vector ℂ A L) (bhmvStateSpace.vector ℂ A L') =
            spaceBracket A (∑ jv, (∏ j, q.coeff (jv j : ℕ)) •
              SkeinModule.mk (standardOrientation 3) ℂ A (Z jv))) ∧
      ∀ O : Subring ℂ,
        (∀ (L : FramedLink (𝓡 3) Space) (j : Fin L.numComponents → ℕ),
          spaceBracket A (SkeinModule.threadEach (standardOrientation 3) A L
            fun c => vColour A ^ j c) ∈ O) →
        q ∈ Submodule.span O (range fun j : ℕ => vColour A ^ j) →
        ∀ x ∈ vLattice O A g, ∀ y ∈ vLattice O A g, Φ x y ∈ O := by
  have hV : ∀ x ∈ shells hφ, x ∉ standardHandlebodyUnion [g] ∧
      x ∉ F '' (standardHandlebodyUnion [g] : Set Space) := fun x hx => by
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact hsep j p hp
  obtain ⟨T, hT, hTthread⟩ := exists_tripleUnion hF hl hFo A hF' hr hFH (shells hφ) hV
  set c := SkeinModule.threadEach ((standardOrientation 3).restrict (shells hφ)) A
    (meridianLink hφ hd) fun _ => q
  let pre := T.compr₂ ((spaceBracket A).comp (LinearMap.applyₗ c))
  let rad := pairingRadical ℂ A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
    (isOrientationPreserving_standardHandlebodyOrientation [g])
  let pre' := (rad.liftQ pre.flip fun y hy => LinearMap.mem_ker.2 <| LinearMap.ext fun x => by
    show spaceBracket A (T.flip y x c) = 0
    rw [tripleUnion_right_eq_zero hF hl hFo hF' hr hFH hV hT hy, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]).flip
  let Φ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ :=
    rad.liftQ pre' fun x hx => LinearMap.mem_ker.2 <| Submodule.linearMap_qext _
      (LinearMap.ext fun y => by
        show spaceBracket A (T x y c) = 0
        rw [tripleUnion_left_eq_zero hF hl hFo hFH hV hT hx, LinearMap.zero_apply,
          LinearMap.zero_apply, map_zero])
  have hΦ : ∀ x y, Φ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      spaceBracket A (T x y c) := fun _ _ => rfl
  refine ⟨Φ, fun L L' => ?_, fun O hO hq x hx y hy => ?_⟩
  · obtain ⟨Z, hZ, hval⟩ := exists_tripleUnion_meridians hF hl hFo hφ hd hFH hV hT q L L'
    exact ⟨Z, hZ, (hΦ _ _).trans (congrArg (spaceBracket A) hval)⟩
  · induction hx using Submodule.span_induction with
    | zero => simp
    | add x x' _ _ ih ih' => rw [map_add, LinearMap.add_apply]; exact add_mem ih ih'
    | smul r x _ ih =>
      rw [Subring.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact mul_mem r.2 ih
    | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | add y y' _ _ ih ih' => rw [map_add]; exact add_mem ih ih'
    | smul r y _ ih =>
      rw [Subring.smul_def, map_smul, smul_eq_mul]
      exact mul_mem r.2 ih
    | mem y hy =>
    obtain ⟨L, j, rfl⟩ := hx
    obtain ⟨L', j', rfl⟩ := hy
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, hΦ]
    exact spaceBracket_tripleUnion_mem hTthread hO hq (meridianLink hφ hd) L L' j j'

end Links

/-- **The mirror pairing.** With a polynomial divisible by the root polynomials up to `N`, the
pairing of the handlebody with its mirror image is the closure trace round the band on petal
vectors, and it is integral on the links coloured by powers of `v`. -/
theorem exists_mirrorPairing {δ : ℂ} (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (q : ℂ[X]) {N : ℕ}
    (hq : ∀ n ≤ N, rootPoly A n ∣ q) (hdet : ∀ n ≤ N, IsUnit (TL.gramMatrix δ n).det) (g : ℕ) :
    ∃ Φ : bhmvStateSpace ℂ A [g] →ₗ[ℂ] bhmvStateSpace ℂ A [g] →ₗ[ℂ] ℂ,
      (∀ a b : Fin g → ℕ, (∀ j, a j + b j ≤ N) →
        ∀ (f : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize a))
          (f' : TLCat.of δ 0 ⟶ TLCat.of δ (petalSize b)),
        Φ (Submodule.mkQ _ (petalVector A δ a f)) (Submodule.mkQ _ (petalVector A δ b f')) =
          q.eval δ ^ g *
            TL.closureTrace (f ≫ TL.petalBand δ a b ≫ TL.reflectHom δ (petalSize b) f')) ∧
      ∀ O : Subring ℂ,
        (∀ (L : FramedLink (𝓡 3) Space) (j : Fin L.numComponents → ℕ),
          spaceBracket A (SkeinModule.threadEach (standardOrientation 3) A L
            fun c => vColour A ^ j c) ∈ O) →
        q ∈ Submodule.span O (range fun j : ℕ => vColour A ^ j) →
        ∀ x ∈ vLattice O A g, ∀ y ∈ vLattice O A g, Φ x y ∈ O := by
  classical
  obtain ⟨F, F', hF, hF', hl, hr, hFo, hFH, hFsh, hFnet⟩ := exists_mirrorMap g
  choose G hG hclear using fun j : Fin g => exists_clearChart (four_le_netHeight g) (petalCentre j)
  choose B₀ hB₀ using fun j => hG j 0 0
  have hφ : ∀ j, IsPositiveEmbedding (standardOrientation 3) (slabMap (G j)) := fun j => by
    rw [← hB₀ j]
    exact isPositiveEmbedding_slabMap (B₀ j).contDiff (B₀ j).injective (B₀ j).det_pos
  have hshell : meridianShell ⊆ modelBox := fun p ⟨_, h, h'⟩ i => by
    fin_cases i
    · exact (sq_lt_one_iff_abs_lt_one _).1 (show p 0 ^ 2 < 1 by linarith [sq_nonneg (p 2)])
    · exact h'.trans (by norm_num)
    · exact (sq_lt_one_iff_abs_lt_one _).1 (show p 2 ^ 2 < 1 by linarith [sq_nonneg (p 0)])
  have hd : Pairwise fun j k => Disjoint (slabMap (G j) '' meridianShell)
      (slabMap (G k) '' meridianShell) := fun j k h => by
    have := (pairwise_disjoint_boxes B₀ h).mono (image_mono hshell) (image_mono hshell)
    rwa [hB₀, hB₀] at this
  obtain ⟨Φ, hlink, hint⟩ := exists_linkPairing hF hl hFo A hF' hr hFH hφ hd
    (fun j p hp => hFsh j (G j) (hclear j) p hp) q
  refine ⟨Φ, fun a b ha f f' => ?_, hint⟩
  suffices h : ∀ (D : PlanarMatching 0 (petalSize a)) (E : PlanarMatching 0 (petalSize b)),
      Φ (Submodule.mkQ _ (petalVector A δ a (TL.diagram δ D)))
          (Submodule.mkQ _ (petalVector A δ b (TL.diagram δ E))) =
        q.eval δ ^ g * TL.closureTrace
          (TL.diagram δ D ≫ TL.petalBand δ a b ≫ TL.diagram δ E.reflect) by
    refine LinearMap.congr_fun (LinearMap.congr_fun
      (f := Φ.compl₁₂ ((Submodule.mkQ _).comp (petalVector A δ a))
        ((Submodule.mkQ _).comp (petalVector A δ b)))
      (g := q.eval δ ^ g • ((Linear.comp (S := ℂ) _ _ _).compl₁₂ LinearMap.id
        ((Linear.leftComp ℂ _ (TL.petalBand δ a b)).comp
          (TL.reflectHom δ (petalSize b)))).compr₂ TL.closureTrace)
      ((TL.basis δ 0 _).ext fun D => (TL.basis δ 0 _).ext fun E => ?_) f) f'
    simpa [TL.basis_apply, Linear.comp] using h D E
  intro D E
  obtain ⟨L, hL⟩ := exists_link_petalNet a D
  obtain ⟨L₀, hL₀⟩ := exists_link_petalNet b E
  obtain ⟨L', hiso, hL'⟩ := exists_turnedOver hL₀
  have hvec : bhmvStateSpace.vector ℂ A L₀ = bhmvStateSpace.vector ℂ A L' :=
    congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hiso)
  obtain ⟨Z, hZ, hval⟩ := hlink L L'
  rw [petalVector_diagram hL, petalVector_diagram hL₀]
  change Φ (bhmvStateSpace.vector ℂ A L) (bhmvStateSpace.vector ℂ A L₀) = _
  rw [hvec, hval]
  choose B hB using fun j => hG j (a j) (b j)
  have hY := four_le_netHeight g
  have hlo := petalProfile_neg_lt (petalSize a)
  have hU := isPlanarTangle_petalBottom a D
  have hbox : ∀ jv : Fin g → Fin (q.natDegree + 1),
      Skein.Encircling.HoldsInBoxes (fun j => slabMap (B j).chart)
        (outerSupport B (petalBottom a D) E)
        (fun j => loopedRow (B j).row (circleLevels (jv j : ℕ))) (Z jv) :=
    fun jv => ⟨disjoint_outerSupport B hY (fun p hp => (hU.level_mem hp).2) E, by
      rw [hZ, hL, hL', hFnet _ fun p hp => (mem_petalNet_bounds hp).2.2.1, ← image_union,
        ← planarLift_union, petalNet_eq, petalNet_union_eq B, framed_image_petalMiddle,
        union_assoc, ← iUnion_union_distrib]
      simp only [inBox_loopedRow (fun i => ((B _).abs_row_lt i).trans (by norm_num))
        (fun t ht => ((circleLevels_spec _).2 t ht).trans (by norm_num)), image_union, image_iUnion,
        hB]⟩
  choose ι _ coef T hT using fun j => Skein.Encircling.exists_reduces_of_dvd
    (o := standardOrientation 3) (A := A) _ (B j).row (B j).strictMono_row (B j).abs_row_lt q
    (hq _ (ha j))
  obtain ⟨M, hM, hsum⟩ := Skein.Encircling.exists_sum_reduce q
    (fun j => isPositiveEmbedding_slabMap (B j).contDiff (B j).injective (B j).det_pos)
    (pairwise_disjoint_boxes B) hT (fun _ j _ => circleLevels_spec j) hbox
  have hvalue : ∀ i, spaceBracket A (SkeinModule.mk (standardOrientation 3) ℂ A (M i)) =
      (∏ j, δ ^ (T j (i j)).circles) * TL.closureTrace (TL.diagram δ D ≫
        TL.diagram δ (petalMatching fun j => boxDiagram (T j (i j))) ≫
        TL.diagram δ E.reflect) := fun i => by
    rw [Skein.Encircling.mk_eq_pow_smul_of_isPlanarTangle isPositiveEmbedding_slabMap_id
      ((hM i).2.trans (framed_image_splitTangles B _ E fun j => T j (i j)).symm)
      (isPlanarTangle_petalNet B hY (fun j => T j (i j)) hlo hU E), ← hδ, map_smul,
      Skein.SpaceBracket.spaceBracket_empty, smul_eq_mul, mul_one,
      closureTrace_diagram_comp_comp, zero_add, Finset.prod_pow_eq_pow_sum, ← pow_add,
      add_assoc]
  rw [hsum, map_sum]
  simp only [map_smul, hvalue, smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine sum_prod_closureTrace B D E coef T fun j m m' => ?_
  subst hδ
  exact Skein.Encircling.Reduces.sum_coef_eq isPositiveEmbedding_slabMap_id
    (Skein.SpaceBracket.mk_empty_ne_zero A) (hdet _ (ha j)) (B j).strictMono_row (B j).abs_row_lt
    (hT j) m m'

end Canon.BHMVPlanar

end
