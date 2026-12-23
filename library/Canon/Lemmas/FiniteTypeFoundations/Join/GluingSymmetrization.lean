import Canon.Lemmas.FiniteTypeFoundations.Join.KernelGluing

/-!
# The gluing pairing commutes with symmetrisation of the skeleton colours

Gluing a diagram to the coloured legs of a mixed diagram and then putting the other legs in all
orders on intervals gives the same as doing this in the other order.

## Main definitions and results

* `FiniteTypeFoundations.kernelSymmetrization`: the symmetrisation of the skeleton colours.
* `FiniteTypeFoundations.kernelGluing_kernelSymmetrization`: the exchange.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi Jacobi.Diagram Jacobi.TangleDiagram

variable {S Y : Type} {C : TangleDiagram (S ⊕ Y)} {D : TangleDiagram Y} {φ : D.L ↪ C.L}
  (hmem : ∀ y, ∀ l ∈ D.legs y, φ l ∈ C.legs (Sum.inr y))
  (h : D.forgetColours.GlueAdmissible C φ)
  (h0 : ∀ y, (D.forgetColours.glueInto C φ h).numLegs (Sum.inr y) = 0)

include hmem in
/-- A leg of the mixed diagram on the skeleton is not glued. -/
theorem matching_inr_of_isLeft {z : C.L} (hz : (C.site z).isLeft) :
    matching φ (Sum.inr z) = Sum.inr z := by
  refine matching_inr_of_not_exists φ ?_
  rintro ⟨l, rfl⟩
  rw [C.site_eq_of_mem (hmem _ l (D.mem_legs_site l))] at hz
  simp at hz

include h0 in
/-- A leg that is left lies on the skeleton. -/
theorem exists_eq_inr_isLeft (x : (D.forgetColours.glueInto C φ h).L) :
    ∃ z : C.L, x.1 = Sum.inr z ∧ (C.site z).isLeft := by
  obtain ⟨t, ht⟩ := (D.forgetColours.glueInto C φ h).legs_cover x
  rcases t with s | y
  · obtain ⟨z, hz, he⟩ := List.mem_filterMap.mp ht
    refine ⟨z, ?_, by rw [C.site_eq_of_mem hz]; rfl⟩
    by_cases hm : matching φ (Sum.inr z) = Sum.inr z
    · rw [dif_pos hm] at he
      exact (congrArg Subtype.val (Option.some.inj he)).symm
    · rw [dif_neg hm] at he
      cases he
  · have e := List.length_eq_zero_iff.mp (h0 y)
    rw [e] at ht
    exact absurd ht List.not_mem_nil

/-- The legs that are left are the legs on the skeleton. -/
def leftLegEquiv :
    ((D.forgetColours.glueInto C φ h).skeletonPart h0).L ≃ {z : C.L // (C.site z).isLeft} :=
  (Equiv.ofBijective (fun z : {z : C.L // (C.site z).isLeft} =>
    (⟨Sum.inr z.1, matching_inr_of_isLeft hmem z.2⟩ :
      ((D.forgetColours.glueInto C φ h).skeletonPart h0).L))
    ⟨fun _ _ e => Subtype.ext (Sum.inr_injective (congrArg Subtype.val e)), fun x => by
      obtain ⟨z, hz, hl⟩ := exists_eq_inr_isLeft h h0 x
      exact ⟨⟨z, hl⟩, Subtype.ext hz.symm⟩⟩).symm

theorem leftLegEquiv_symm_val (z : {z : C.L // (C.site z).isLeft}) :
    ((leftLegEquiv hmem h h0).symm z).1 = Sum.inr z.1 :=
  rfl

/-- The site of a leg that is left. -/
theorem site_leftLegEquiv (x : ((D.forgetColours.glueInto C φ h).skeletonPart h0).L) :
    C.site (leftLegEquiv hmem h h0 x).1 =
      Sum.inl (((D.forgetColours.glueInto C φ h).skeletonPart h0).site x) := by
  obtain ⟨z, rfl⟩ := (leftLegEquiv hmem h h0).symm.surjective x
  rw [Equiv.apply_symm_apply]
  obtain ⟨s, hs⟩ := Sum.isLeft_iff.mp z.2
  rw [hs]
  refine congrArg Sum.inl (TangleDiagram.site_eq_of_mem
    ((D.forgetColours.glueInto C φ h).skeletonPart h0) (s := s) ?_).symm
  exact List.mem_filterMap.mpr ⟨z.1, hs ▸ C.mem_legs_site z.1,
    dif_pos (matching_inr_of_isLeft hmem z.2)⟩

variable [Fintype S]

/-- The sites of the skeleton, as sites of mixed diagrams. -/
abbrev skeletonSites (S Y : Type) [Fintype S] : List (S ⊕ Y) :=
  (Finset.univ : Finset S).toList.map Sum.inl

omit hmem h h0 in
theorem mem_skeletonSites {t : S ⊕ Y} : t ∈ skeletonSites S Y ↔ t.isLeft := by
  rcases t with s | y <;> simp [skeletonSites]

omit [Fintype S] in
/-- The numbers of legs on the skeleton are those of the mixed diagram. -/
theorem numLegs_skeletonPart_glueInto (hmem : ∀ y, ∀ l ∈ D.legs y, φ l ∈ C.legs (Sum.inr y))
    (s : S) :
    ((D.forgetColours.glueInto C φ h).skeletonPart h0).numLegs s = C.numLegs (Sum.inl s) := by
  refine (List.length_filterMap_eq_countP).trans (List.countP_eq_length.mpr fun z hz => ?_)
  rw [dif_pos (matching_inr_of_isLeft hmem (by rw [C.site_eq_of_mem hz]; rfl))]
  rfl

variable [DecidableEq S]

/-- A permutation of the legs that are left, as a permutation of the legs of the mixed diagram. -/
def leftPerm (π : Equiv.Perm ((D.forgetColours.glueInto C φ h).skeletonPart h0).L) :
    Equiv.Perm C.L :=
  π.extendDomain (leftLegEquiv hmem h h0)

omit [DecidableEq S] in
/-- The permutations of the legs on the skeleton are those of the legs that are left. -/
theorem sum_legPerms_skeleton {M : Type*} [AddCommMonoid M] (f : Equiv.Perm C.L → M) :
    ∑ π ∈ legPerms C (skeletonSites S Y), f π =
      ∑ π ∈ legPerms ((D.forgetColours.glueInto C φ h).skeletonPart h0)
        (Finset.univ : Finset S).toList, f (leftPerm hmem h h0 π) := by
  symm
  refine Finset.sum_bij (fun π _ => leftPerm hmem h h0 π) (fun π hπ => ?_)
    (fun π _ π' _ e => ?_) (fun ρ hρ => ?_) fun π _ => rfl
  · refine mem_legPerms.mpr fun z => ?_
    by_cases hz : (C.site z).isLeft
    · obtain ⟨x, hx⟩ := (leftLegEquiv hmem h h0).surjective ⟨z, hz⟩
      obtain rfl : (leftLegEquiv hmem h h0 x).1 = z := congrArg Subtype.val hx
      rw [leftPerm, Equiv.Perm.extendDomain_apply_image, site_leftLegEquiv, site_leftLegEquiv,
        (mem_legPerms.mp hπ x).1]
      exact ⟨rfl, fun h' => absurd (mem_skeletonSites.mpr rfl) h'⟩
    · rw [leftPerm, Equiv.Perm.extendDomain_apply_not_subtype _ (leftLegEquiv hmem h h0) hz]
      exact ⟨rfl, fun _ => rfl⟩
  · refine Equiv.ext fun x => ?_
    have e' := Equiv.ext_iff.mp e (leftLegEquiv hmem h h0 x).1
    rw [leftPerm, leftPerm, Equiv.Perm.extendDomain_apply_image,
      Equiv.Perm.extendDomain_apply_image] at e'
    exact (leftLegEquiv hmem h h0).injective (Subtype.ext e')
  · have h1 := mem_legPerms.mp hρ
    have hp : ∀ z, (C.site (ρ z)).isLeft ↔ (C.site z).isLeft := fun z => by rw [(h1 z).1]
    refine ⟨(leftLegEquiv hmem h h0).symm.permCongr (ρ.subtypePerm hp),
      mem_legPerms.mpr fun x => ⟨Sum.inl_injective (β := Y) ?_, fun h' =>
        absurd (Finset.mem_toList.mpr (Finset.mem_univ _)) h'⟩, Equiv.ext fun z => ?_⟩
    · rw [← site_leftLegEquiv hmem h h0, ← site_leftLegEquiv hmem h h0,
        Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
      exact (h1 _).1
    · by_cases hz : (C.site z).isLeft
      · rw [leftPerm, Equiv.Perm.extendDomain_apply_subtype _ (leftLegEquiv hmem h h0) hz]
        simp
      · rw [leftPerm, Equiv.Perm.extendDomain_apply_not_subtype _ (leftLegEquiv hmem h h0) hz]
        exact ((h1 z).2 fun hs => hz (mem_skeletonSites.mp hs)).symm

omit [Fintype S] [DecidableEq S] in
/-- Renaming the legs on the skeleton before or after the gluing. -/
theorem skeletonPart_glueInto_permLegs
    (π : Equiv.Perm ((D.forgetColours.glueInto C φ h).skeletonPart h0).L)
    (h' : D.forgetColours.GlueAdmissible (C.permLegs (leftPerm hmem h h0 π).symm) φ)
    (h0' : ∀ y, (D.forgetColours.glueInto (C.permLegs (leftPerm hmem h h0 π).symm) φ
      h').numLegs (Sum.inr y) = 0) :
    (D.forgetColours.glueInto (C.permLegs (leftPerm hmem h h0 π).symm) φ h').skeletonPart h0' =
      ((D.forgetColours.glueInto C φ h).skeletonPart h0).permLegs π.symm := by
  refine TangleDiagram.mk_legs_congr ((D.graph.sum C.graph).glue (matching φ) h.fst)
    (funext fun s => ?_) ..
  change ((C.legs (Sum.inl s)).map (leftPerm hmem h h0 π).symm).filterMap _ =
    ((C.legs (Sum.inl s)).filterMap _).map π.symm
  refine List.filterMap_map.trans (Eq.trans ?_ List.map_filterMap.symm)
  refine List.filterMap_congr fun z hz => ?_
  have hl : (C.site z).isLeft := by rw [C.site_eq_of_mem hz]; rfl
  obtain ⟨x, hx⟩ := (leftLegEquiv hmem h h0).surjective ⟨z, hl⟩
  obtain rfl : (leftLegEquiv hmem h h0 x).1 = z := congrArg Subtype.val hx
  have e : (leftPerm hmem h h0 π).symm (leftLegEquiv hmem h h0 x).1 =
      (leftLegEquiv hmem h h0 (π.symm x)).1 := by
    rw [leftPerm, Equiv.Perm.extendDomain_symm, Equiv.Perm.extendDomain_apply_image]
  have hw : ∀ w, (leftLegEquiv hmem h h0 w).1 = (leftLegEquiv hmem h h0 w).1 →
      Sum.inr (leftLegEquiv hmem h h0 w).1 = w.1 := fun w _ => by
    rw [← leftLegEquiv_symm_val hmem h h0, Equiv.symm_apply_apply]
  refine (congrArg (fun w : C.L => if hl : matching φ (Sum.inr w) = Sum.inr w then
    some (⟨Sum.inr w, hl⟩ : {y : D.L ⊕ C.L // matching φ y = y}) else none) e).trans ?_
  refine (dif_pos (matching_inr_of_isLeft hmem (leftLegEquiv hmem h h0 _).2)).trans ?_
  refine Eq.trans ?_ (congrArg (Option.map π.symm)
    (dif_pos (matching_inr_of_isLeft hmem hl))).symm
  refine congrArg some (Subtype.ext ?_)
  refine (hw _ rfl).trans ?_
  exact congrArg (fun w => (π.symm w).1) (Subtype.ext (hw x rfl)).symm

omit hmem h h0

variable [Fintype Y] [DecidableEq Y]

omit [Fintype Y] [DecidableEq Y] [DecidableEq S] in
theorem nodup_skeletonSites : (skeletonSites S Y).Nodup :=
  (Finset.nodup_toList _).map Sum.inl_injective

/-- The symmetrisation of the colours on the skeleton side of mixed diagrams. -/
def kernelSymmetrization :
    TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk) →ₗ[ℚ]
      TangleSpace ℚ (kernelKinds (Y := Y) (skeletonKinds fun _ : S => false)) :=
  symmetrization ℚ (skeletonSites S Y) _ _ nodup_skeletonSites
    (fun t ht => by
      rcases t with s | y
      · exact ⟨rfl, rfl⟩
      · exact absurd (mem_skeletonSites.mp ht) (by simp))
    (fun t ht => by
      rcases t with s | y
      · exact absurd (mem_skeletonSites.mpr rfl) ht
      · rfl)

omit [DecidableEq S] [DecidableEq Y] in
open Classical in
/-- The symmetrised value of one way of gluing. -/
theorem sum_skeletonClass_glueInto (φ : D.L ↪ C.L) :
    (∑ π ∈ legPerms C (skeletonSites S Y),
      if hπ : D.IsJoining (C.permLegs π.symm) φ then
        ((D.forgetColours.glueInto (C.permLegs π.symm) φ hπ.2).skeletonClass ℚ
          (kernelKinds (skeletonKinds fun _ : S => false)) :
            TangleSpace ℚ (skeletonKinds fun _ : S => false))
      else 0) =
      (if hφ : D.IsJoining C φ then
        if h0 : ∀ y, (D.forgetColours.glueInto C φ hφ.2).numLegs (Sum.inr y) = 0 then
          ∑ π ∈ legPerms ((D.forgetColours.glueInto C φ hφ.2).skeletonPart h0)
            (Finset.univ : Finset S).toList,
            TangleSpace.of ℚ (skeletonKinds fun _ : S => false)
              (((D.forgetColours.glueInto C φ hφ.2).skeletonPart h0).permLegs π.symm)
        else 0
      else 0) := by
  have hfix : ∀ π ∈ legPerms C (skeletonSites S Y), ∀ y,
      (C.permLegs π.symm).legs (Sum.inr y) = C.legs (Sum.inr y) := fun π hπ y =>
    map_legs_of_notMem (symm_mem_legPerms hπ) fun e => by
      have := mem_skeletonSites.mp e
      simp at this
  have hiff : ∀ π ∈ legPerms C (skeletonSites S Y),
      (D.IsJoining (C.permLegs π.symm) φ ↔ D.IsJoining C φ) := fun π hπ =>
    and_congr (forall_congr' fun y => by rw [hfix π hπ y]; exact Iff.rfl) Iff.rfl
  have hnum : ∀ π ∈ legPerms C (skeletonSites S Y), ∀ hC hπ', ∀ y,
      (D.forgetColours.glueInto (C.permLegs π.symm) φ hπ').numLegs (Sum.inr y) =
        (D.forgetColours.glueInto C φ hC).numLegs (Sum.inr y) := fun π hπ hC hπ' y => by
    change (List.filterMap _ ((C.permLegs π.symm).legs (Sum.inr y))).length = _
    rw [hfix π hπ y]
    rfl
  by_cases hφ : D.IsJoining C φ
  · rw [dif_pos hφ]
    by_cases h0 : ∀ y, (D.forgetColours.glueInto C φ hφ.2).numLegs (Sum.inr y) = 0
    · rw [dif_pos h0, sum_legPerms_skeleton hφ.1 hφ.2 h0]
      refine Finset.sum_congr rfl fun π hπ => ?_
      have hmemπ : leftPerm hφ.1 hφ.2 h0 π ∈ legPerms C (skeletonSites S Y) := by
        refine mem_legPerms.mpr fun z => ?_
        by_cases hz : (C.site z).isLeft
        · obtain ⟨x, hx⟩ := (leftLegEquiv hφ.1 hφ.2 h0).surjective ⟨z, hz⟩
          obtain rfl : (leftLegEquiv hφ.1 hφ.2 h0 x).1 = z := congrArg Subtype.val hx
          rw [leftPerm, Equiv.Perm.extendDomain_apply_image, site_leftLegEquiv,
            site_leftLegEquiv, (mem_legPerms.mp hπ x).1]
          exact ⟨rfl, fun h' => absurd (mem_skeletonSites.mpr rfl) h'⟩
        · rw [leftPerm, Equiv.Perm.extendDomain_apply_not_subtype _
            (leftLegEquiv hφ.1 hφ.2 h0) hz]
          exact ⟨rfl, fun _ => rfl⟩
      have hπ' := (hiff _ hmemπ).mpr hφ
      rw [dif_pos hπ']
      refine (dif_pos fun y => (hnum _ hmemπ hφ.2 hπ'.2 y).trans (h0 y)).trans ?_
      exact congrArg _ (skeletonPart_glueInto_permLegs hφ.1 hφ.2 h0 π hπ'.2 _)
    · rw [dif_neg h0]
      refine Finset.sum_eq_zero fun π hπ => ?_
      rw [dif_pos ((hiff π hπ).mpr hφ)]
      exact dif_neg fun e => h0 fun y =>
        (hnum π hπ hφ.2 ((hiff π hπ).mpr hφ).2 y).symm.trans (e y)
  · rw [dif_neg hφ]
    exact Finset.sum_eq_zero fun π hπ => dif_neg fun e => hφ ((hiff π hπ).mp e)

/-- **The gluing pairing commutes with symmetrisation of the skeleton colours.** -/
theorem kernelGluing_kernelSymmetrization
    (x : TangleSpace ℚ (kernelKinds (Y := Y) fun _ : S => SiteKind.asterisk))
    (d : TangleSpace ℚ (fun _ : Y => SiteKind.asterisk)) :
    kernelGluing Y (skeletonKinds fun _ : S => false) (kernelSymmetrization x) d =
      intervalEquiv (X := S) (kernelGluing Y (fun _ : S => SiteKind.asterisk) x d) := by
  classical
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]
  | hof C =>
  induction d using TangleSpace.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hof D =>
    rw [kernelSymmetrization]
    refine (congrArg (fun z => kernelGluing Y (skeletonKinds fun _ : S => false) z _)
      (TangleSpace.lift_of _ _ _ _ _ _ C)).trans ?_
    have key : ∀ π : Equiv.Perm C.L,
        kernelGluing Y (skeletonKinds fun _ : S => false)
          (TangleSpace.of ℚ _ (C.permLegs π.symm)) (TangleSpace.of ℚ _ D) =
        ∑ φ : D.L ↪ C.L, if hπ : D.IsJoining (C.permLegs π.symm) φ then
          ((D.forgetColours.glueInto (C.permLegs π.symm) φ hπ.2).skeletonClass ℚ
            (kernelKinds (skeletonKinds fun _ : S => false)) :
              TangleSpace ℚ (skeletonKinds fun _ : S => false))
        else 0 := fun π => kernelGluing_of_of_eq_sum (C.permLegs π.symm) D
    rw [sum_map_reorderings _ nodup_skeletonSites, map_smul, LinearMap.smul_apply, map_sum,
      LinearMap.sum_apply, Finset.sum_congr rfl fun π _ => key π]
    refine Eq.trans (congrArg ((List.map (fun s => ((C.numLegs s).factorial : ℚ)⁻¹)
      (skeletonSites S Y)).prod • ·) Finset.sum_comm) ?_
    rw [kernelGluing_of_of_eq_sum]
    refine Finset.smul_sum.trans (Eq.trans ?_ (map_sum (intervalEquiv (X := S)) _ _).symm)
    refine Finset.sum_congr rfl fun φ _ => ?_
    refine (congrArg ((List.map (fun s => ((C.numLegs s).factorial : ℚ)⁻¹)
      (skeletonSites S Y)).prod • ·) (sum_skeletonClass_glueInto φ)).trans ?_
    by_cases hφ : D.IsJoining C φ
    · rw [dif_pos hφ, dif_pos hφ]
      by_cases h0 : ∀ y, (D.forgetColours.glueInto C φ hφ.2).numLegs (Sum.inr y) = 0
      · rw [dif_pos h0]
        refine Eq.symm ((congrArg (intervalEquiv (X := S)) (dif_pos h0)).trans
          ((intervalEquiv_of _).trans (congrArg₂ (· • ·) ?_ rfl)))
        rw [List.map_map, ← Finset.prod_map_toList]
        exact congrArg List.prod (List.map_congr_left fun s _ =>
          congrArg (fun n : ℕ => ((n.factorial : ℚ))⁻¹)
            (numLegs_skeletonPart_glueInto hφ.2 h0 hφ.1 s))
      · rw [dif_neg h0]
        exact (smul_zero _).trans
          ((congrArg (intervalEquiv (X := S)) (dif_neg h0)).trans (map_zero _)).symm
    · rw [dif_neg hφ, dif_neg hφ]
      exact (smul_zero _).trans (map_zero _).symm

end FiniteTypeFoundations

end
