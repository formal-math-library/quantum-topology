/-
Coordinates of a twice marked punctured sphere with the marked points at zero and infinity.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# A marked punctured sphere as a punctured plane

A set which embeds in the two-sphere with finite complement, without two of its points, is a
plane without finitely many points, zero among them, in which one of the two points is zero and
the other infinity.  The coordinate may be turned so that no other puncture lies in a closed
sector about the positive axis.

## Main results

* `FloerAnalysis.exists_planeCoordinate`.
* `FloerAnalysis.exists_planeCoordinate_near`: the sector may lie near the first point.
-/

open Set Metric Topology

noncomputable section

namespace FloerAnalysis

/-- The coordinate of the sphere off `v`: the stereographic projection from `v`. -/
def sphereCoordinate (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℂ :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  (stereographic' 2 v).trans
    (Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.symm.toHomeomorph
      |>.toOpenPartialHomeomorph)

/-- The coordinate is defined off its centre of projection. -/
theorem sphereCoordinate_source (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereCoordinate v).source = {v}ᶜ := by
  simp [sphereCoordinate]

/-- The coordinate takes every value. -/
theorem sphereCoordinate_target (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereCoordinate v).target = univ := by
  simp [sphereCoordinate]

/-- The coordinate with a given turn about the second point. -/
theorem exists_planeCoordinate_of_turn {S : Type*} [TopologicalSpace S] {A : Set S}
    {g : A → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hg : IsEmbedding g)
    (hfin : (range g)ᶜ.Finite) {a b : S} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) {w : ℂ}
    (hw : w ≠ 0) (hwp : ∀ y ∉ range g,
      let ζ := w * (sphereCoordinate (g ⟨a, ha⟩) y - sphereCoordinate (g ⟨a, ha⟩) (g ⟨b, hb⟩))
      ¬(ζ.im = 0 ∧ 0 < ζ.re)) :
    ∃ (f : S → ℂ) (P : Set ℂ) (η : ℝ), 0 < η ∧ P.Finite ∧
      IsEmbedding ((A \ {a, b}).domRestrict f) ∧ f '' (A \ {a, b}) = (insert 0 P)ᶜ ∧
      (∀ p ∈ P, ¬|p.im| ≤ η * p.re) ∧
      (∀ C : Set ℂ, IsClosed C → Disjoint C P →
        IsCompact (({a, b} : Set S) ∪ (A \ {a, b}) ∩ f ⁻¹' C)) ∧
      (∀ K : Set S, IsCompact K → K ⊆ A → ∀ p ∈ P, ∃ r > 0,
        Disjoint (ball p r) (f '' (K \ {a, b}))) ∧
      (∀ C ⊆ A \ {a, b}, (b ∈ closure C ↔ (0 : ℂ) ∈ closure (f '' C)) ∧
        (a ∈ closure C ↔ ¬Bornology.IsBounded (f '' C))) ∧
      ∀ y : A, f y = w *
        (sphereCoordinate (g ⟨a, ha⟩) (g y) - sphereCoordinate (g ⟨a, ha⟩) (g ⟨b, hb⟩)) := by
  classical
  set v := g ⟨a, ha⟩ with hv
  set Φ₀ := sphereCoordinate v with hΦ₀
  set q := Φ₀ (g ⟨b, hb⟩)
  -- the coordinate of the sphere
  set Φ := Φ₀.trans ((Homeomorph.addRight (-q)).trans
    (Homeomorph.mulLeft₀ w hw)).toOpenPartialHomeomorph with hΦd
  have hsrc : Φ.source = {v}ᶜ := by simp [Φ, Φ₀, sphereCoordinate_source]
  have htgt : Φ.target = univ := by simp [Φ, Φ₀, sphereCoordinate_target]
  have happ : ∀ y, Φ y = w * (Φ₀ y - q) := fun y => by simp [Φ, sub_eq_add_neg]
  set P := Φ '' (range g)ᶜ with hP
  have hne : ∀ y : A, (y : S) ≠ a → g y ∈ Φ.source := fun y hy => by
    rw [hsrc]
    exact fun h => hy (congrArg Subtype.val (hg.injective (hv ▸ h) : y = ⟨a, ha⟩))
  have hb0 : Φ (g ⟨b, hb⟩) = 0 := by rw [happ, sub_self, mul_zero]
  have hnr : ∀ y, y ∉ range g → y ∈ Φ.source := fun y hy => by
    rw [hsrc]
    exact fun h => hy ⟨_, (mem_singleton_iff.1 h).symm⟩
  have hP0 : ∀ p ∈ P, p ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩ e
    refine hy ⟨⟨b, hb⟩, ?_⟩
    exact (Φ.injOn (hne _ hab.symm) (hnr y hy) (hb0.trans e.symm))
  let f : S → ℂ := fun y => if hy : y ∈ A then Φ (g ⟨y, hy⟩) else 0
  have hf : ∀ y : A, f y = Φ (g y) := fun y => dif_pos y.2
  have hPfin : P.Finite := hfin.image Φ
  -- the slope
  obtain ⟨η, hη, hηP⟩ : ∃ η > 0, ∀ p ∈ P, ¬|p.im| ≤ η * p.re := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ¬|p.im| ≤ η * p.re := by
      refine hPfin.eventually_all.2 fun p hp => ?_
      have hoff : ¬(p.im = 0 ∧ 0 < p.re) := by
        obtain ⟨y, hy, rfl⟩ := hp
        rw [happ]
        exact hwp y hy
      rcases eq_or_ne p.im 0 with hi | hi
      · have hr : p.re < 0 := lt_of_le_of_ne (not_lt.1 fun h => hoff ⟨hi, h⟩)
          fun h => hP0 p hp (Complex.ext h hi)
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        rw [hi, abs_zero, not_le]
        exact mul_neg_of_pos_of_neg hη hr
      · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds
          (show 0 < |p.im| / (|p.re| + 1) by positivity)), self_mem_nhdsWithin]
          with η h (hη : 0 < η)
        rw [lt_div_iff₀ (by positivity)] at h
        rw [not_le]
        nlinarith [le_abs_self p.re]
    obtain ⟨η, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨η, h2, h1⟩
  have himg : f '' (A \ {a, b}) = (insert 0 P)ᶜ := by
    ext ζ
    constructor
    · rintro ⟨y, ⟨hy, hyab⟩, rfl⟩
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hyab
      rw [hf ⟨y, hy⟩]
      rintro (h | ⟨z, hz, hze⟩)
      · exact hyab.2 (congrArg Subtype.val (hg.injective
          (Φ.injOn (hne _ hyab.1) (hne _ hab.symm) (h.trans hb0.symm))))
      · exact hz ⟨⟨y, hy⟩, Φ.injOn (hne _ hyab.1) (hnr z hz) hze.symm⟩
    · intro hζ
      have ht : ζ ∈ Φ.target := htgt ▸ mem_univ ζ
      by_cases hr : Φ.symm ζ ∈ range g
      · obtain ⟨y, hy⟩ := hr
        have hval : f y = ζ := by rw [hf y, hy, Φ.right_inv ht]
        refine ⟨y, ⟨y.2, ?_⟩, hval⟩
        rintro (h | h)
        · have := Φ.map_target ht
          rw [hsrc, ← hy] at this
          exact this (by rw [hv]; exact congrArg g (Subtype.ext h))
        · refine hζ (Or.inl ?_)
          rw [← hval, hf y, show y = ⟨b, hb⟩ from Subtype.ext h, hb0]
      · exact absurd ⟨_, hr, Φ.right_inv ht⟩ (fun h => hζ (Or.inr h))
  refine ⟨f, P, η, hη, hPfin, ?_, himg, hηP, fun C hC hCP => ?_, fun K hK hKA p hp => ?_,
    fun C hC => ?_, fun y => by rw [hf y, happ]⟩
  · have h1 : IsEmbedding fun y : (A \ {a, b} : Set S) =>
        (⟨g ⟨y, y.2.1⟩, hne _ fun h => y.2.2 (Or.inl h)⟩ : Φ.source) :=
      (hg.comp (IsEmbedding.inclusion (sdiff_subset (s := A) (t := {a, b})))).codRestrict _ _
    have h2 := Φ.toHomeomorphSourceTarget.isEmbedding.comp h1
    convert IsEmbedding.subtypeVal.comp h2 using 1
    funext y
    exact hf ⟨y, y.2.1⟩
  · -- closed sets avoiding the punctures
    set Ĉ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      (Φ.source ∩ Φ ⁻¹' (insert 0 C)ᶜ)ᶜ with hĈ
    have hcl : IsClosed Ĉ := by
      refine (Φ.continuousOn.isOpen_inter_preimage Φ.open_source ?_).isClosed_compl
      exact (isClosed_singleton.union hC).isOpen_compl
    have hsub : Ĉ ⊆ range g := fun y hy => by_contra fun hyn => hy ⟨hnr y hyn, fun h => h.elim
      (hP0 _ ⟨y, hyn, rfl⟩) fun h => disjoint_left.1 hCP h ⟨y, hyn, rfl⟩⟩
    have hc : IsCompact (g ⁻¹' Ĉ) := hg.isInducing.isCompact_preimage' hcl.isCompact hsub
    convert hc.image continuous_subtype_val using 1
    ext y
    constructor
    · intro hy
      have hyA : y ∈ A := by
        rcases hy with (rfl | rfl) | hy
        exacts [ha, hb, hy.1.1]
      refine ⟨⟨y, hyA⟩, fun h => ?_, rfl⟩
      have h2 := h.2
      simp only [mem_preimage, mem_compl_iff, mem_insert_iff, ← hf ⟨y, hyA⟩, not_or] at h2
      rcases hy with (rfl | rfl) | hy
      · exact absurd h.1 (by rw [hsrc]; exact not_not.2 rfl)
      · exact h2.1 (by rw [hf ⟨y, hyA⟩, hb0])
      · exact h2.2 hy.2
    · rintro ⟨z, hz, rfl⟩
      by_cases hza : (z : S) = a
      · exact Or.inl (Or.inl hza)
      by_cases hzb : (z : S) = b
      · exact Or.inl (Or.inr hzb)
      refine Or.inr ⟨⟨z.2, fun h => h.elim hza hzb⟩, ?_⟩
      by_contra hzC
      refine hz ⟨hne z hza, fun h => ?_⟩
      rw [mem_insert_iff, ← hf z] at h
      exact h.elim (fun h => himg.subset (mem_image_of_mem f
        (show (z : S) ∈ A \ {a, b} from ⟨z.2, fun h' => h'.elim hza hzb⟩)) (Or.inl h)) hzC
  · -- compact sets stay away from the punctures
    obtain ⟨y, hy, rfl⟩ := hp
    have hKc : IsCompact (g '' (Subtype.val ⁻¹' K)) := by
      refine IsCompact.image ?_ hg.continuous
      exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK
        (by simpa using hKA)
    have hyK : y ∈ Φ.source ∩ (g '' (Subtype.val ⁻¹' K))ᶜ :=
      ⟨hnr y hy, fun h => hy (image_subset_range _ _ h)⟩
    have hO : IsOpen (Φ '' (Φ.source ∩ (g '' (Subtype.val ⁻¹' K))ᶜ)) :=
      Φ.isOpen_image_of_subset_source (Φ.open_source.inter hKc.isClosed.isOpen_compl)
        inter_subset_left
    obtain ⟨r, hr, hball⟩ := isOpen_iff.1 hO _ (mem_image_of_mem Φ hyK)
    refine ⟨r, hr, disjoint_left.2 fun ζ hζ hζ' => ?_⟩
    obtain ⟨z, ⟨hzs, hzK⟩, rfl⟩ := hball hζ
    obtain ⟨x, ⟨hxK, hxab⟩, hx⟩ := hζ'
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hxab
    refine hzK ⟨⟨x, hKA hxK⟩, hxK, Φ.injOn (hne _ hxab.1) hzs ?_⟩
    rw [← hf ⟨x, hKA hxK⟩, hx]
  · -- the two marked points
    have hcl : ∀ y : A, ((y : S) ∈ closure C ↔ g y ∈ closure (g '' (Subtype.val ⁻¹' C))) := by
      intro y
      rw [← Set.mem_preimage (f := g), ← hg.isInducing.closure_eq_preimage_closure_image]
      rw [closure_subtype, Subtype.image_preimage_coe,
        inter_eq_right.2 (hC.trans sdiff_subset)]
    have hCsrc : g '' (Subtype.val ⁻¹' C) ⊆ Φ.source := by
      rintro _ ⟨z, hz, rfl⟩
      exact hne z fun h => (hC hz).2 (Or.inl h)
    have hfC : Φ '' (g '' (Subtype.val ⁻¹' C)) = f '' C := by
      ext ζ
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, hf z⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨⟨y, (hC hy).1⟩, hy, rfl⟩, (hf ⟨y, (hC hy).1⟩).symm⟩
    refine ⟨?_, ?_⟩
    · rw [show b = ((⟨b, hb⟩ : A) : S) from rfl, hcl]
      have hs : g ⟨b, hb⟩ ∈ Φ.source := hne _ hab.symm
      constructor
      · intro h
        rw [← hb0, ← hfC]
        exact mem_closure_image (Φ.continuousAt hs) h
      · intro h
        rw [← hfC] at h
        have h0 : (0 : ℂ) ∈ Φ.target := htgt ▸ mem_univ _
        have := mem_closure_image (Φ.continuousAt_symm h0) h
        rw [← hb0, Φ.left_inv hs] at this
        rwa [image_image, (image_congr fun z hz => Φ.left_inv (hCsrc hz)), image_id'] at this
    · rw [show a = ((⟨a, ha⟩ : A) : S) from rfl, hcl, ← hv]
      constructor
      · intro h hbd
        have hK : IsCompact (closure (f '' C)) := hbd.isCompact_closure
        have hsy : IsCompact (Φ.symm '' closure (f '' C)) :=
          hK.image_of_continuousOn (Φ.continuousOn_symm.mono (htgt ▸ subset_univ _))
        have hsub : g '' (Subtype.val ⁻¹' C) ⊆ Φ.symm '' closure (f '' C) := fun z hz =>
          ⟨Φ z, subset_closure (hfC ▸ mem_image_of_mem Φ hz), Φ.left_inv (hCsrc hz)⟩
        obtain ⟨ζ, -, hζ⟩ := closure_minimal hsub hsy.isClosed h
        have := Φ.map_target (htgt ▸ mem_univ ζ : ζ ∈ Φ.target)
        rw [hζ, hsrc] at this
        exact this rfl
      · intro hbd
        by_contra hv'
        refine hbd (hfC ▸ Bornology.IsBounded.subset (IsCompact.isBounded ?_)
          (image_mono subset_closure))
        refine isClosed_closure.isCompact.image_of_continuousOn (Φ.continuousOn.mono ?_)
        rw [hsrc]
        exact fun z hz h => hv' (mem_singleton_iff.1 h ▸ hz)

/-- The coordinate. -/
theorem exists_planeCoordinate {S : Type*} [TopologicalSpace S] {A : Set S}
    {g : A → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hg : IsEmbedding g)
    (hfin : (range g)ᶜ.Finite) {a b : S} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ∃ (f : S → ℂ) (P : Set ℂ) (η : ℝ), 0 < η ∧ P.Finite ∧
      IsEmbedding ((A \ {a, b}).domRestrict f) ∧ f '' (A \ {a, b}) = (insert 0 P)ᶜ ∧
      (∀ p ∈ P, ¬|p.im| ≤ η * p.re) ∧
      (∀ C : Set ℂ, IsClosed C → Disjoint C P →
        IsCompact (({a, b} : Set S) ∪ (A \ {a, b}) ∩ f ⁻¹' C)) ∧
      (∀ K : Set S, IsCompact K → K ⊆ A → ∀ p ∈ P, ∃ r > 0,
        Disjoint (ball p r) (f '' (K \ {a, b}))) ∧
      ∀ C ⊆ A \ {a, b}, (b ∈ closure C ↔ (0 : ℂ) ∈ closure (f '' C)) ∧
        (a ∈ closure C ↔ ¬Bornology.IsBounded (f '' C)) := by
  classical
  set Φ₀ := sphereCoordinate (g ⟨a, ha⟩)
  set q := Φ₀ (g ⟨b, hb⟩)
  set E₀ : Set ℂ := (fun y => Φ₀ y - q) '' ((range g)ᶜ)
  have hE₀ : E₀.Finite := hfin.image _
  -- the turn
  have hturn : ∃ w : ℂ, w ≠ 0 ∧ ∀ p ∈ E₀, ¬((w * p).im = 0 ∧ 0 < (w * p).re) := by
    obtain ⟨t, ht⟩ := ((Ioo_infinite (show -Real.pi < Real.pi by linarith [Real.pi_pos])).sdiff
      ((hE₀.image Complex.arg).preimage (f := fun t : ℝ => -t) neg_injective.injOn)).nonempty
    refine ⟨Complex.exp (t * Complex.I), Complex.exp_ne_zero _, fun p hp hh => ?_⟩
    rcases eq_or_ne p 0 with rfl | hp0
    · simp at hh
    · refine ht.2 ⟨p, hp, ?_⟩
      have hz : Complex.arg (Complex.exp (t * Complex.I) * p) = 0 :=
        Complex.arg_eq_zero_iff.2 ⟨hh.2.le, hh.1⟩
      have h1 : Complex.exp (t * Complex.I) * p = (‖p‖ : ℂ) := by
        have := Complex.norm_mul_exp_arg_mul_I (Complex.exp (t * Complex.I) * p)
        rw [hz] at this
        simpa [Complex.norm_exp_ofReal_mul_I] using this.symm
      have h2 : p = (‖p‖ : ℂ) * Complex.exp ((-t : ℝ) * Complex.I) := by
        rw [← h1]
        push_cast
        rw [neg_mul, Complex.exp_neg]
        field_simp
      rw [h2, Complex.arg_real_mul _ (norm_pos_iff.2 hp0), Complex.arg_exp_mul_I,
        toIocMod_eq_self]
      refine ⟨?_, ?_⟩ <;> rcases ht.1 with ⟨h3, h4⟩ <;> linarith
  obtain ⟨w, hw, hwp⟩ := hturn
  obtain ⟨f, P, η, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    exists_planeCoordinate_of_turn hg hfin ha hb hab hw fun y hy => hwp _ ⟨y, hy, rfl⟩
  exact ⟨f, P, η, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The coordinate of a marked point and a second one so near it that the sector about the
positive axis lies in a given neighbourhood of the first. -/
theorem exists_planeCoordinate_near {S : Type*} [TopologicalSpace S] {A : Set S}
    {g : A → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hg : IsEmbedding g)
    (hfin : (range g)ᶜ.Finite) {a : S} (ha : a ∈ A) {O : Set S} (hO : O ∈ 𝓝 a) :
    ∃ b ∈ A, a ≠ b ∧ b ∈ O ∧ ∃ (f : S → ℂ) (P : Set ℂ) (η : ℝ), 0 < η ∧ P.Finite ∧
      IsEmbedding ((A \ {a, b}).domRestrict f) ∧ f '' (A \ {a, b}) = (insert 0 P)ᶜ ∧
      (∀ p ∈ P, ¬|p.im| ≤ η * p.re) ∧
      (∀ C : Set ℂ, IsClosed C → Disjoint C P →
        IsCompact (({a, b} : Set S) ∪ (A \ {a, b}) ∩ f ⁻¹' C)) ∧
      (∀ K : Set S, IsCompact K → K ⊆ A → ∀ p ∈ P, ∃ r > 0,
        Disjoint (ball p r) (f '' (K \ {a, b}))) ∧
      (∀ C ⊆ A \ {a, b}, (b ∈ closure C ↔ (0 : ℂ) ∈ closure (f '' C)) ∧
        (a ∈ closure C ↔ ¬Bornology.IsBounded (f '' C))) ∧
      (A \ {a, b}) ∩ f ⁻¹' {ζ | |ζ.im| ≤ η * ζ.re} ⊆ O := by
  classical
  set v := g ⟨a, ha⟩ with hv
  set Φ₀ := sphereCoordinate v
  have hsrc : Φ₀.source = {v}ᶜ := sphereCoordinate_source v
  -- outside a bounded set the points are near the centre
  obtain ⟨W, hWo, hW⟩ := hg.isInducing.isOpen_iff.1
    (isOpen_interior.preimage (continuous_subtype_val : Continuous (Subtype.val : A → S))
      (t := interior O))
  have hvW : v ∈ W := by
    show (⟨a, ha⟩ : A) ∈ g ⁻¹' W
    rw [hW]
    exact (mem_interior_iff_mem_nhds.2 hO : a ∈ interior O)
  have hK : IsCompact (Φ₀ '' Wᶜ) := hWo.isClosed_compl.isCompact.image_of_continuousOn
    (Φ₀.continuousOn.mono (hsrc ▸ compl_subset_compl.2 (singleton_subset_iff.2 hvW)))
  obtain ⟨R, hR⟩ := (hK.union (hfin.image Φ₀).isCompact).isBounded.subset_closedBall 0
  -- the second point, beyond all these
  have hfar : ((range g)ᶜ).Finite := hfin
  obtain ⟨x, hxR, hx⟩ : ∃ x : ℝ, max R 0 < x ∧ Φ₀.symm (x : ℂ) ∈ range g := by
    by_contra! h
    refine (Ioi_infinite (max R 0)).mono (fun x hx => ?_)
      (hfar.preimage (f := fun x : ℝ => Φ₀.symm (x : ℂ)) fun x _ y _ hxy => ?_)
    · exact h x hx
    · exact Complex.ofReal_injective (Φ₀.symm.injOn
        (show (x : ℂ) ∈ Φ₀.target from sphereCoordinate_target v ▸ mem_univ _)
        (show (y : ℂ) ∈ Φ₀.target from sphereCoordinate_target v ▸ mem_univ _) hxy)
  obtain ⟨⟨b, hb⟩, hgb⟩ := hx
  have htx : (x : ℂ) ∈ Φ₀.target := sphereCoordinate_target v ▸ mem_univ _
  have hqb : Φ₀ (g ⟨b, hb⟩) = x := by rw [hgb, Φ₀.right_inv htx]
  have hab : a ≠ b := by
    rintro rfl
    have := Φ₀.map_target htx
    rw [hsrc, ← hgb] at this
    exact this rfl
  have hwp : ∀ y ∉ range g, ¬(((1 : ℂ) * (Φ₀ y - Φ₀ (g ⟨b, hb⟩))).im = 0 ∧
      0 < ((1 : ℂ) * (Φ₀ y - Φ₀ (g ⟨b, hb⟩))).re) := fun y hy h => by
    have h1 := mem_closedBall_zero_iff.1 (hR (Or.inr ⟨y, hy, rfl⟩))
    have h2 := h.2
    simp only [one_mul, hqb, Complex.sub_re, Complex.ofReal_re] at h2
    linarith [Complex.re_le_norm (Φ₀ y), le_max_left R 0]
  obtain ⟨f, P, η, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    exists_planeCoordinate_of_turn hg hfin ha hb hab one_ne_zero hwp
  have hbO : b ∈ O := by
    by_contra hbO
    have hgW : g ⟨b, hb⟩ ∈ Wᶜ := fun h => by
      have h' : (⟨b, hb⟩ : A) ∈ g ⁻¹' W := h
      rw [hW] at h'
      exact hbO (interior_subset h')
    have h1' := mem_closedBall_zero_iff.1 (hR (Or.inl (mem_image_of_mem Φ₀ hgW)))
    rw [hqb] at h1'
    linarith [Complex.re_le_norm (x : ℂ), Complex.ofReal_re x, le_max_left R 0]
  refine ⟨b, hb, hab, hbO, f, P, η, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  rintro y ⟨⟨hyA, hyab⟩, hy⟩
  by_contra hyO
  have hgW : g ⟨y, hyA⟩ ∈ Wᶜ := fun h => by
    have h' : (⟨y, hyA⟩ : A) ∈ g ⁻¹' W := h
    rw [hW] at h'
    exact hyO (interior_subset h')
  have h1' := mem_closedBall_zero_iff.1 (hR (Or.inl (mem_image_of_mem Φ₀ hgW)))
  have hy' : |(f y).im| ≤ η * (f y).re := hy
  have hre : 0 ≤ (f y).re :=
    (mul_nonneg_iff_of_pos_left h1).1 ((abs_nonneg _).trans hy')
  rw [h9 ⟨y, hyA⟩, one_mul, hqb, Complex.sub_re, Complex.ofReal_re] at hre
  linarith [Complex.re_le_norm (Φ₀ (g ⟨y, hyA⟩)), le_max_left R 0]

end FloerAnalysis

end
