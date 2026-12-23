import Canon.Lemmas.CobordismProgram.Realization.Cylinder
import Canon.Lemmas.CobordismProgram.Realization.Cells
import Canon.Lemmas.CobordismProgram.Realization.Homotopy
import Canon.Lemmas.CobordismProgram.LoopHomotopy
import Canon.CobordismProgram.Theta.Proofs.TwoOpens
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# The unit of a realization at a pushout

The unit `K ⟶ Sing|K|` is a weak equivalence at a pushout along a monomorphism when it is one at
the three corners: in the realization of the union of the two mapping cylinders two open collars
deform onto the halves, and singular simplices small for them are enough.

## Main results

* `CobordismProgram.Realization.isWeakEquivalence_toSSet_map_toTop_map`: weak equivalences give
  weak equivalences of singular simplicial sets of realizations.
* `CobordismProgram.Realization.isWeakEquivalence_unit_of_isPushout`: the gluing step.
-/

open CategoryTheory Limits Simplicial Opposite SSet Set
open Canon (singularIn)

noncomputable section

namespace CobordismProgram.Realization

/-- A map with an inverse up to homotopy gives a weak equivalence of singular simplicial sets. -/
theorem isWeakEquivalence_toSSet_map_of_homotopic {X Y : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ X)
    (h₁ : (f ≫ g).hom.Homotopic (𝟙 X : X ⟶ X).hom) (h₂ : (g ≫ f).hom.Homotopic (𝟙 Y : Y ⟶ Y).hom) :
    HigherCat.IsWeakEquivalence (TopCat.toSSet.map f) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ (TopCat.toSSet.map g) ?_ ?_
  · rw [← Functor.map_comp, ← TopCat.toSSet.map_id]
    exact mk_toSSet_eq_of_homotopic h₁
  · rw [← Functor.map_comp, ← TopCat.toSSet.map_id]
    exact mk_toSSet_eq_of_homotopic h₂

/-- A weak equivalence gives a weak equivalence of singular simplicial sets of realizations. -/
theorem isWeakEquivalence_toSSet_map_toTop_map {K L : SSet.{0}} {f : K ⟶ L}
    (hf : HigherCat.IsWeakEquivalence f) :
    HigherCat.IsWeakEquivalence (TopCat.toSSet.map (toTop.map f)) := by
  obtain ⟨g, h₁, h₂⟩ := isHomotopyEquiv_toTop_map hf
  exact isWeakEquivalence_toSSet_map_of_homotopic _ (TopCat.ofHom g) h₁ h₂

/-- The unit is a weak equivalence at the source of a weak equivalence exactly when it is one at
the target. -/
theorem isWeakEquivalence_unit_iff {K L : SSet.{0}} {f : K ⟶ L}
    (hf : HigherCat.IsWeakEquivalence f) :
    HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app K) ↔
      HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app L) := by
  have hnat : f ≫ sSetTopAdj.unit.app L =
      sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (toTop.map f) := sSetTopAdj.unit.naturality f
  refine ⟨fun h => hf.of_comp_left ?_, fun h => ?_⟩
  · rw [hnat]
    exact h.comp (isWeakEquivalence_toSSet_map_toTop_map hf)
  · refine (isWeakEquivalence_toSSet_map_toTop_map hf).of_comp_right ?_
    rw [← hnat]
    exact hf.comp h

/-- The singular simplices of a space inside a set, as a map to the simplices in the set. -/
def liftSingularIn {S Z : TopCat.{0}} (k : S ⟶ Z) {W : Set Z} (hW : range k ⊆ W) :
    TopCat.toSSet.obj S ⟶ (singularIn W : SSet.{0}) :=
  Subcomplex.lift (TopCat.toSSet.map k) (by
    rintro L _ ⟨σ, rfl⟩ z
    rw [Theta.toSSet_map_apply]
    exact hW ⟨_, rfl⟩)

/-- An embedded subspace onto which a set deforms, keeping the subspace fixed, carries the
singular simplices in the set up to weak equivalence. -/
theorem isWeakEquivalence_liftSingularIn {S Z : TopCat.{0}} {k : S ⟶ Z}
    (hk : Topology.IsEmbedding k) {W : Set Z} (hkW : range k ⊆ W)
    (E : C(Z × unitInterval, Z)) (hEW : ∀ z ∈ W, ∀ s, E (z, s) ∈ W) (h₀ : ∀ z, E (z, 0) = z)
    (hfix : ∀ a s, E (k a, s) = k a) (h₁ : ∀ z ∈ W, E (z, 1) ∈ range k) :
    Canon.IsWeakEquivalence (liftSingularIn k hkW) := by
  let incl : TopCat.of W ⟶ Z := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hincl : range incl ⊆ W := by rintro _ ⟨w, rfl⟩; exact w.2
  have : IsIso (liftSingularIn incl hincl) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun L => ?_
    refine (isIso_iff_bijective _).2 ⟨fun a b h => ?_, fun σ => ?_⟩
    · refine ((TopCat.of W).toSSetObjEquiv L).injective (ContinuousMap.ext fun z => Subtype.ext ?_)
      exact congrArg (fun t => Z.toSSetObjEquiv L t.1 z) h
    · refine ⟨((TopCat.of W).toSSetObjEquiv L).symm
        ⟨fun z => ⟨Z.toSSetObjEquiv L σ.1 z, σ.2 z⟩,
          (Z.toSSetObjEquiv L σ.1).continuous.subtype_mk _⟩, Subtype.ext ?_⟩
      refine (Z.toSSetObjEquiv L).injective (ContinuousMap.ext fun z => ?_)
      rfl
  choose g hg using fun w : W => h₁ w w.2
  let k' : S ⟶ TopCat.of W := TopCat.ofHom ⟨fun a => ⟨k a, hkW ⟨a, rfl⟩⟩, by fun_prop⟩
  have hgc : Continuous g := hk.continuous_iff.2 (by
    rw [show (k : S → Z) ∘ g = fun w : W => E (w.1, 1) from funext hg]
    fun_prop)
  have hw : HigherCat.IsWeakEquivalence (TopCat.toSSet.map k') := by
    refine isWeakEquivalence_toSSet_map_of_homotopic k' (TopCat.ofHom ⟨g, hgc⟩) ?_ ?_
    · convert ContinuousMap.Homotopic.refl (𝟙 S : S ⟶ S).hom
      refine TopCat.hom_ext (ContinuousMap.ext fun a => hk.injective ?_)
      exact (hg _).trans (hfix a 1)
    · exact ContinuousMap.Homotopic.symm ⟨{
        toFun := fun p => ⟨E (p.2.1, p.1), hEW _ p.2.2 _⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun w => Subtype.ext (h₀ _)
        map_one_left := fun w => Subtype.ext (hg w).symm }⟩
  have e : TopCat.toSSet.map k' ≫ liftSingularIn incl hincl = liftSingularIn k hkW := by
    rw [← cancel_mono (singularIn W).ι, Category.assoc]
    rfl
  rw [← e]
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).2 hw).comp (.of_isIso _)

section Collars

variable {A X₁ X₂ Q : SSet.{0}} {j₁ : A ⟶ X₁} {j₂ : A ⟶ X₂} {inl : cylinder j₁ ⟶ Q}
  {inr : cylinder j₂ ⟶ Q} (sq : IsPushout (cylinder.start j₁) (cylinder.start j₂) inl inr)

include sq

/-- The signed height of the union of two mapping cylinders along their free ends. -/
def signedLevel : toTop.obj Q ⟶ TopCat.of ℝ :=
  (isPushout_toTop_map sq).desc
    (TopCat.ofHom ⟨fun c => -(cylinder.level j₁ c : ℝ), (cylinder.level j₁).hom.continuous.neg⟩)
    (cylinder.level j₂) (by
    ext a
    change -cylinder.level j₁ (toTop.map (cylinder.start j₁) a) =
      cylinder.level j₂ (toTop.map (cylinder.start j₂) a)
    rw [cylinder.level_start, cylinder.level_start, neg_zero])

/-- The signed height on the first cylinder. -/
theorem signedLevel_inl (c : |cylinder j₁|) :
    signedLevel sq (toTop.map inl c) = -cylinder.level j₁ c :=
  ConcreteCategory.congr_hom ((isPushout_toTop_map sq).inl_desc _ _ _) c

/-- The signed height on the second cylinder. -/
theorem signedLevel_inr (c : |cylinder j₂|) :
    signedLevel sq (toTop.map inr c) = cylinder.level j₂ c :=
  ConcreteCategory.congr_hom ((isPushout_toTop_map sq).inr_desc _ _ _) c

/-- Every point lies in one of the two cylinders. -/
theorem exists_inl_or_inr (z : |Q|) :
    (∃ c, toTop.map inl c = z) ∨ ∃ c, toTop.map inr c = z :=
  exists_eq_or_exists_eq_of_isPushout (isPushout_toTop_map sq) z

/-- Exchanging the cylinders negates the signed height. -/
theorem signedLevel_flip (z : |Q|) : signedLevel sq.flip z = -signedLevel sq z := by
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_inl_or_inr sq z
  · rw [signedLevel_inr sq.flip, signedLevel_inl, neg_neg]
  · rw [signedLevel_inl sq.flip, signedLevel_inr]

/-- Squeezing the second collar, as a map into paths. -/
def squeezeCollarPath : toTop.obj Q ⟶ TopCat.of C(unitInterval, |Q|) :=
  (isPushout_toTop_map sq).desc (TopCat.ofHom (ContinuousMap.const'.comp (toTop.map inl).hom))
    (cylinder.squeeze j₂ ≫ TopCat.ofHom ⟨fun γ => (toTop.map inr).hom.comp γ,
      ContinuousMap.continuous_postcomp _⟩) (by
      ext a s
      change toTop.map inl (toTop.map (cylinder.start j₁) a) =
        toTop.map inr ((cylinder.squeeze j₂ (toTop.map (cylinder.start j₂) a) :
          C(unitInterval, |cylinder j₂|)) s)
      rw [cylinder.squeeze_start]
      exact ConcreteCategory.congr_hom (isPushout_toTop_map sq).w a)

/-- Squeezing the second collar onto the first cylinder. -/
def squeezeCollar : C(|Q| × unitInterval, |Q|) :=
  (squeezeCollarPath sq).hom.uncurry

/-- Squeezing fixes the first cylinder. -/
theorem squeezeCollar_inl (c : |cylinder j₁|) (s : unitInterval) :
    squeezeCollar sq (toTop.map inl c, s) = toTop.map inl c :=
  ContinuousMap.congr_fun (show (squeezeCollarPath sq (toTop.map inl c) : C(unitInterval, |Q|)) =
    ContinuousMap.const _ (toTop.map inl c) from
      ConcreteCategory.congr_hom ((isPushout_toTop_map sq).inl_desc _ _ _) c) s

/-- Squeezing on the second cylinder. -/
theorem squeezeCollar_inr (c : |cylinder j₂|) (s : unitInterval) :
    squeezeCollar sq (toTop.map inr c, s) =
      toTop.map inr ((cylinder.squeeze j₂ c : C(unitInterval, |cylinder j₂|)) s) :=
  ContinuousMap.congr_fun (show (squeezeCollarPath sq (toTop.map inr c) : C(unitInterval, |Q|)) =
    (toTop.map inr).hom.comp (cylinder.squeeze j₂ c) from
      ConcreteCategory.congr_hom ((isPushout_toTop_map sq).inr_desc _ _ _) c) s

/-- Squeezing starts at the identity. -/
theorem squeezeCollar_zero (z : |Q|) : squeezeCollar sq (z, 0) = z := by
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_inl_or_inr sq z
  · exact squeezeCollar_inl sq c 0
  · rw [squeezeCollar_inr, cylinder.squeeze_zero]

/-- Squeezing does not raise the signed height. -/
theorem signedLevel_squeezeCollar_le (z : |Q|) (s : unitInterval) :
    (signedLevel sq (squeezeCollar sq (z, s)) : ℝ) ≤ signedLevel sq z := by
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_inl_or_inr sq z
  · rw [squeezeCollar_inl]
  · rw [squeezeCollar_inr, signedLevel_inr, signedLevel_inr]
    exact cylinder.level_squeeze_le j₂ c s

/-- Squeezing lowers the signed height at most to zero. -/
theorem min_le_signedLevel_squeezeCollar (z : |Q|) (s : unitInterval) :
    min (signedLevel sq z : ℝ) 0 ≤ signedLevel sq (squeezeCollar sq (z, s)) := by
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_inl_or_inr sq z
  · rw [squeezeCollar_inl]
    exact min_le_left _ _
  · rw [squeezeCollar_inr, signedLevel_inr, signedLevel_inr]
    exact (min_le_right _ _).trans (cylinder.level_nonneg j₂ _)

/-- Points below the middle of the second collar end in the first cylinder. -/
theorem squeezeCollar_one_mem {z : |Q|} (hz : (signedLevel sq z : ℝ) < 1 / 2) :
    squeezeCollar sq (z, 1) ∈ range (toTop.map inl) := by
  obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := exists_inl_or_inr sq z
  · exact ⟨c, (squeezeCollar_inl sq c 1).symm⟩
  · rw [signedLevel_inr] at hz
    obtain ⟨a, ha⟩ := cylinder.squeeze_one_mem j₂ hz.le
    refine ⟨toTop.map (cylinder.start j₁) a, ?_⟩
    rw [squeezeCollar_inr, ← ha]
    exact ConcreteCategory.congr_hom (isPushout_toTop_map sq).w a

/-- The first open collar: below the middle of the second one. -/
def collar : Set |Q| :=
  {z | (signedLevel sq z : ℝ) < 1 / 2}

/-- The first cylinder lies in the first collar. -/
theorem range_inl_subset_collar : range (toTop.map inl) ⊆ collar sq := by
  rintro _ ⟨c, rfl⟩
  change (signedLevel sq (toTop.map inl c) : ℝ) < 1 / 2
  rw [signedLevel_inl]
  have := cylinder.level_nonneg j₁ c
  linarith

/-- The first collar is open. -/
theorem isOpen_collar : IsOpen (collar sq) :=
  isOpen_lt (signedLevel sq).hom.continuous continuous_const

/-- Squeezing keeps both collars. -/
theorem squeezeCollar_mem {z : |Q|} (s : unitInterval) :
    (z ∈ collar sq → squeezeCollar sq (z, s) ∈ collar sq) ∧
      (z ∈ collar sq.flip → squeezeCollar sq (z, s) ∈ collar sq.flip) := by
  refine ⟨fun h => (signedLevel_squeezeCollar_le sq z s).trans_lt h, fun h => ?_⟩
  change (signedLevel sq.flip _ : ℝ) < 1 / 2
  change (signedLevel sq.flip z : ℝ) < 1 / 2 at h
  rw [signedLevel_flip sq] at h ⊢
  rcases min_le_iff.1 (min_le_signedLevel_squeezeCollar sq z s) with h' | h' <;> linarith

/-- The first cylinder carries the singular simplices in the first collar. -/
theorem isWeakEquivalence_lift_collar :
    Canon.IsWeakEquivalence (liftSingularIn (toTop.map inl) (range_inl_subset_collar sq)) := by
  have : Mono inl := Adhesive.mono_of_isPushout_of_mono_right sq
  exact isWeakEquivalence_liftSingularIn (isClosedEmbedding_toTop_map inl).isEmbedding _
    (squeezeCollar sq) (fun z hz s => (squeezeCollar_mem sq s).1 hz) (squeezeCollar_zero sq)
    (squeezeCollar_inl sq) fun z hz => squeezeCollar_one_mem sq hz

/-- The unit is a weak equivalence at the union of two mapping cylinders along their free ends
when it is one at their source and at their targets. -/
theorem isWeakEquivalence_unit_union
    (hA : HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app A))
    (h₁ : HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app X₁))
    (h₂ : HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app X₂)) :
    HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app Q) := by
  have hinl : Mono inl := Adhesive.mono_of_isPushout_of_mono_right sq
  let mid := cylinder.start j₁ ≫ inl
  have hmid : range (toTop.map mid) ⊆ collar sq ∩ collar sq.flip := by
    rintro _ ⟨a, rfl⟩
    refine ⟨range_inl_subset_collar sq ⟨toTop.map (cylinder.start j₁) a, ?_⟩,
      range_inl_subset_collar sq.flip ⟨toTop.map (cylinder.start j₂) a, ?_⟩⟩
    · simp [mid]
    · simp [mid, sq.w]
  have hmidWE : Canon.IsWeakEquivalence (liftSingularIn (toTop.map mid) hmid) := by
    refine isWeakEquivalence_liftSingularIn (isClosedEmbedding_toTop_map mid).isEmbedding hmid
      ((squeezeCollar sq.flip).comp ⟨fun p => (squeezeCollar sq p, p.2), by fun_prop⟩) ?_ ?_ ?_ ?_
    · intro z hz s
      have hU := (squeezeCollar_mem sq s).1 hz.1
      have hV := (squeezeCollar_mem sq s).2 hz.2
      exact ⟨(squeezeCollar_mem sq.flip s).2 hU, (squeezeCollar_mem sq.flip s).1 hV⟩
    · intro z
      change squeezeCollar sq.flip (squeezeCollar sq (z, 0), 0) = z
      rw [squeezeCollar_zero, squeezeCollar_zero]
    · intro a s
      change squeezeCollar sq.flip (squeezeCollar sq (toTop.map mid a, s), s) = toTop.map mid a
      rw [show toTop.map mid a = toTop.map inl (toTop.map (cylinder.start j₁) a) by simp [mid],
        squeezeCollar_inl, show toTop.map inl (toTop.map (cylinder.start j₁) a) =
          toTop.map inr (toTop.map (cylinder.start j₂) a) from
            ConcreteCategory.congr_hom (isPushout_toTop_map sq).w a,
        squeezeCollar_inl sq.flip]
    · intro z hz
      obtain ⟨c, hc⟩ := squeezeCollar_one_mem sq hz.1
      have hV := (squeezeCollar_mem sq 1).2 hz.2
      rw [← hc] at hV
      change (signedLevel sq.flip (toTop.map inl c) : ℝ) < 1 / 2 at hV
      rw [signedLevel_inr sq.flip] at hV
      obtain ⟨a, ha⟩ := cylinder.squeeze_one_mem j₁ hV.le
      refine ⟨a, ?_⟩
      change toTop.map mid a = squeezeCollar sq.flip (squeezeCollar sq (z, 1), 1)
      rw [← hc, squeezeCollar_inr sq.flip, ← ha]
      simp [mid]
  have hU := isWeakEquivalence_lift_collar sq
  have hV := isWeakEquivalence_lift_collar sq.flip
  have hc₁ := (isWeakEquivalence_unit_iff (cylinder.isWeakEquivalence_retr j₁)).2 h₁
  have hc₂ := (isWeakEquivalence_unit_iff (cylinder.isWeakEquivalence_retr j₂)).2 h₂
  rw [← HigherCat.Bridge.isWeakEquivalence_iff] at hA hc₁ hc₂ ⊢
  let aU := sSetTopAdj.unit.app _ ≫ liftSingularIn (toTop.map inl) (range_inl_subset_collar sq)
  let aV := sSetTopAdj.unit.app _ ≫
    liftSingularIn (toTop.map inr) (range_inl_subset_collar sq.flip)
  let aM := sSetTopAdj.unit.app A ≫ liftSingularIn (toTop.map mid) hmid
  have nat {K : SSet.{0}} (f : K ⟶ Q) :
      f ≫ sSetTopAdj.unit.app Q = sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (toTop.map f) :=
    sSetTopAdj.unit.naturality f
  have sq' := SSet.Subcomplex.BicartSq.isPushout (A₁ := singularIn (collar sq ∩ collar sq.flip))
    (A₂ := singularIn (collar sq)) (A₃ := singularIn (collar sq.flip))
    (A₄ := singularIn (collar sq) ⊔ singularIn (collar sq.flip))
    ⟨rfl, (Theta.singularIn_inter _ _).symm⟩
  have wi : cylinder.start j₁ ≫ aU = aM ≫ Subcomplex.homOfLE
      (Canon.singularIn.mono inter_subset_left) := by
    rw [← cancel_mono (singularIn (collar sq)).ι]
    simp only [aU, aM, mid, Category.assoc, liftSingularIn, Subcomplex.lift_ι,
      Subcomplex.homOfLE_ι, Functor.map_comp]
    exact (sSetTopAdj.unit.naturality_assoc (cylinder.start j₁) _)
  have wj : cylinder.start j₂ ≫ aV = aM ≫ Subcomplex.homOfLE
      (Canon.singularIn.mono inter_subset_right) := by
    rw [← cancel_mono (singularIn (collar sq.flip)).ι]
    simp only [aV, aM, mid, Category.assoc, liftSingularIn, Subcomplex.lift_ι,
      Subcomplex.homOfLE_ι, sq.w, Functor.map_comp]
    exact (sSetTopAdj.unit.naturality_assoc (cylinder.start j₂) _)
  let p := sq.desc (aU ≫ Subcomplex.homOfLE le_sup_left) (aV ≫ Subcomplex.homOfLE le_sup_right)
    (by rw [reassoc_of% wi, reassoc_of% wj]; rfl)
  have hp : p ≫ (singularIn (collar sq) ⊔ singularIn (collar sq.flip)).ι =
      sSetTopAdj.unit.app Q := by
    refine sq.hom_ext ?_ ?_
    · rw [sq.inl_desc_assoc, nat]
      simp only [aU, Category.assoc, Subcomplex.homOfLE_ι]
      rfl
    · rw [sq.inr_desc_assoc, nat]
      simp only [aV, Category.assoc, Subcomplex.homOfLE_ι]
      rfl
  rw [← hp]
  refine (Canon.IsWeakEquivalence.of_isPushout_map sq sq' wi wj (sq.inl_desc _ _ _)
    (sq.inr_desc _ _ _) (hA.comp hmidWE) (hc₁.comp hU) (hc₂.comp hV)).comp
    (Theta.isWeakEquivalence_small (isOpen_collar sq) (isOpen_collar sq.flip) ?_)
  refine eq_univ_of_forall fun z => ?_
  by_cases h : (signedLevel sq z : ℝ) < 1 / 2
  · exact Or.inl h
  · right
    change (signedLevel sq.flip z : ℝ) < 1 / 2
    rw [signedLevel_flip sq]
    linarith

end Collars

/-- The unit is a weak equivalence at a pushout along a monomorphism when it is one at the three
corners. -/
theorem isWeakEquivalence_unit_of_isPushout {A B X P : SSet.{0}} {i : A ⟶ B} {j : A ⟶ X}
    {k : B ⟶ P} {l : X ⟶ P} (sq : IsPushout i j k l) [Mono i]
    (hA : HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app A))
    (hB : HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app B))
    (hX : HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app X)) :
    HigherCat.IsWeakEquivalence (sSetTopAdj.unit.app P) := by
  have sq' := IsPushout.of_hasPushout (cylinder.start i) (cylinder.start j)
  let c := sq'.desc (cylinder.retr i ≫ k) (cylinder.retr j ≫ l) (by
    rw [← Category.assoc, ← Category.assoc, cylinder.start_retr, cylinder.start_retr, sq.w])
  have hc : HigherCat.IsWeakEquivalence c := by
    rw [← HigherCat.Bridge.isWeakEquivalence_iff]
    exact Canon.IsWeakEquivalence.of_isPushout_map sq' sq (a := 𝟙 A) (b := cylinder.retr i)
      (c := cylinder.retr j) (by rw [Category.id_comp, cylinder.start_retr])
      (by rw [Category.id_comp, cylinder.start_retr]) (sq'.inl_desc _ _ _) (sq'.inr_desc _ _ _)
      (.id A) ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (cylinder.isWeakEquivalence_retr i))
      ((HigherCat.Bridge.isWeakEquivalence_iff _).2 (cylinder.isWeakEquivalence_retr j))
  exact (isWeakEquivalence_unit_iff hc).1 (isWeakEquivalence_unit_union sq' hA hB hX)

end CobordismProgram.Realization
