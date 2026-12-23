/-
The records of decorated cobordisms respect the local relations.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.SurfaceNeck
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Window
import Canon.Lemmas.StatementNotions.Mutation.DiskSpan

/-!
# The records of decorated cobordisms

The records of decorated cobordisms that are related by one of the three local relations satisfy
this relation in the category of abstract dotted cobordisms, and under every function of abstract
dotted cobordisms that respects the local relations.

## Main results

* `ComparisonTheorems.WehrliEmbedded.Records.apply_eq_zero`, `Records.homMk_eq_zero`: a sphere without
  dots.
* `ComparisonTheorems.WehrliEmbedded.Records.apply_eq`, `Records.homMk_eq`: a sphere with one dot.
* `ComparisonTheorems.WehrliEmbedded.Records.apply_eq_add`, `Records.homMk_eq_add`: a neck.
-/

open Set Metric Topology BarNatan BarNatan.CylinderCobordism FurtherNotions FurtherNotions.AnnularCobordism
  KhovanovB.Wehrli

namespace ComparisonTheorems.WehrliEmbedded

/-- A ball in the cylinder is an open set. -/
theorem IsBall.isOpenEmbedding {e : ℂ × ℝ → ℂ × ℝ} (he : IsBall e) : IsOpenEmbedding e :=
  IsWindow.isOpenEmbedding ⟨he.1, he.2.1, he.2.2.1, he.2.2.2⟩

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}
  {T T' : Set ℂ} {A A₁ A₂ : DecoratedCobordism (range p) T T'} {C C₁ C₂ : DottedCobordism X Y}
  {e : ℂ × ℝ → ℂ × ℝ} {a b : ℂ × ℝ} {M : Type*} [AddCommGroup M] {f : DottedCobordism X Y → M}

/-- A decorated cobordism has finitely many components. -/
theorem DecoratedCobordism.finite_pieces (A : DecoratedCobordism (range p) T T') :
    Finite (pieces A.surface) :=
  (finite_pieces_of_isNeatSurface A.isCobordism.2.2.2.2.1 A.isCobordism.2.2.1 A.surface_subset).1

/-- The value of the record of a surface with a sphere without dots is zero. -/
theorem Records.apply_eq_zero (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hA : Records p γ γ' A.surface A.dots C) (hf : IsLocal f) (he : IsBall e)
    (h : A.LooksLike e sphere ∅) : f C = 0 := by
  obtain ⟨P, hP⟩ := exists_areComponents hX hY A.isCobordism A.finite_dots
  have := A.finite_pieces
  have := Fintype.ofFinite (pieces A.surface)
  rw [(hP.records_iff hX hY A.isCobordism).1 hA]
  exact hP.apply_record_eq_zero hf hX hY A.isCobordism he.isOpenEmbedding
    (interior_solidCylinder ▸ he.2.2.2) h.1 h.2

/-- A sphere with one dot may be left out. -/
theorem Records.apply_eq (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hA : Records p γ γ' A.surface A.dots C) (hA₁ : Records p γ γ' A₁.surface A₁.dots C₁)
    (hf : IsLocal f) (he : IsBall e) (h : A.LooksLike e sphere {a}) (h₁ : A₁.LooksLike e ∅ ∅)
    (ho : A.AgreeOff A₁ e) : f C = f C₁ := by
  obtain ⟨P, hP⟩ := exists_areComponents hX hY A.isCobordism A.finite_dots
  obtain ⟨P₁, hP₁⟩ := exists_areComponents hX hY A₁.isCobordism A₁.finite_dots
  have := A.finite_pieces
  have := A₁.finite_pieces
  have := Fintype.ofFinite (pieces A.surface)
  have := Fintype.ofFinite (pieces A₁.surface)
  rw [(hP.records_iff hX hY A.isCobordism).1 hA, (hP₁.records_iff hX hY A₁.isCobordism).1 hA₁]
  have ha : a ∈ sphere := h.1.le (A.dots_subset_surface (h.2.ge rfl))
  exact hP.apply_record_eq hP₁ hf hX hY A.isCobordism he.isOpenEmbedding h.1 ha h.2 h₁.1 ho.1 ho.2

/-- A neck may be cut. -/
theorem Records.apply_eq_add (hp : Function.Injective p) (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (hA : Records p γ γ' A.surface A.dots C)
    (hA₁ : Records p γ γ' A₁.surface A₁.dots C₁) (hA₂ : Records p γ γ' A₂.surface A₂.dots C₂)
    (hf : IsLocal f) (he : IsBall e) (ha : 0 < a.2) (hb : b.2 < 0) (h : A.LooksLike e neck ∅)
    (h₁ : A₁.LooksLike e caps {a}) (h₂ : A₂.LooksLike e caps {b}) (ho₁ : A.AgreeOff A₁ e)
    (ho₂ : A.AgreeOff A₂ e) : f C = f C₁ + f C₂ := by
  obtain ⟨P, hP⟩ := exists_areComponents hX hY A.isCobordism A.finite_dots
  obtain ⟨P₁, hP₁⟩ := exists_areComponents hX hY A₁.isCobordism A.finite_dots
  have := A.finite_pieces
  have := A₁.finite_pieces
  have := Fintype.ofFinite (pieces A.surface)
  have := Fintype.ofFinite (pieces A₁.surface)
  obtain ⟨L₀, L₁, h0, h1, h2⟩ := hP.exists_apply_record_eq_add hP₁ hf hp hX hY A.isCobordism
    A₁.isCobordism he.isOpenEmbedding (interior_solidCylinder ▸ he.2.2.2) h.1 h₁.1 ho₁.1 h.2
  -- the two surfaces with dots
  have key : ∀ {S S' : Set (ℂ × ℝ)}, S \ range e = S' \ range e → e ⁻¹' S = e ⁻¹' S' → S = S' :=
    fun {S S'} h h' => by
      rw [← sdiff_union_inter S (range e), ← sdiff_union_inter S' (range e), h,
        ← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range, h']
  have hd : ∀ {B : DecoratedCobordism (range p) T T'} {q : ℂ × ℝ}, B.LooksLike e caps {q} →
      A.AgreeOff B e → B.dots = insert (e q) A.dots ∧ q ∈ caps := fun {B q} hB ho => by
    refine ⟨key (ho.2.symm.trans (insert_sdiff_of_mem _ (mem_range_self q)).symm) ?_,
      hB.1.le (B.dots_subset_surface (hB.2.ge rfl))⟩
    rw [hB.2, ← union_singleton, preimage_union, h.2, empty_union, ← image_singleton,
      he.2.1.preimage_image]
  have hne : ∀ q, e q ∉ A.dots := fun q hq => h.2.le hq
  obtain ⟨hda, ha'⟩ := hd h₁ ho₁
  obtain ⟨hdb, hb'⟩ := hd h₂ ho₂
  rw [hda] at hA₁
  rw [key (ho₂.1.symm.trans ho₁.1) (h₂.1.trans h₁.1.symm), hdb] at hA₂
  rw [(hP.records_iff hX hY A.isCobordism).1 hA, h2,
    ((hP₁.addDot (h0 (mem_image_of_mem e ⟨ha', ha⟩)) (hne a)).records_iff hX hY
      A₁.isCobordism).1 hA₁,
    ((hP₁.addDot (h1 (mem_image_of_mem e ⟨hb', hb⟩)) (hne b)).records_iff hX hY
      A₁.isCobordism).1 hA₂]

/-! ### Wehrli's category -/

/-- The morphisms of Wehrli's category respect the three relations. -/
theorem isLocal_homMk : IsLocal (CobEll.homMk (O := X) (O' := Y)) where
  sphere := CobEll.homMk_eq_zero_of_sphere
  dot := CobEll.homMk_addClosed_zero_one
  neck := CobEll.homMk_neckOff

/-- The record of a surface with a sphere without dots is zero. -/
theorem Records.homMk_eq_zero (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hA : Records p γ γ' A.surface A.dots C) (he : IsBall e) (h : A.LooksLike e sphere ∅) :
    CobEll.homMk C = 0 :=
  hA.apply_eq_zero hX hY isLocal_homMk he h

/-- A sphere with one dot may be left out of the record. -/
theorem Records.homMk_eq (hX : RecordsCurve p T X γ) (hY : RecordsCurve p T' Y γ')
    (hA : Records p γ γ' A.surface A.dots C) (hA₁ : Records p γ γ' A₁.surface A₁.dots C₁)
    (he : IsBall e) (h : A.LooksLike e sphere {a}) (h₁ : A₁.LooksLike e ∅ ∅)
    (ho : A.AgreeOff A₁ e) : CobEll.homMk C = CobEll.homMk C₁ :=
  hA.apply_eq hX hY hA₁ isLocal_homMk he h h₁ ho

/-- A neck of the record may be cut. -/
theorem Records.homMk_eq_add (hp : Function.Injective p) (hX : RecordsCurve p T X γ)
    (hY : RecordsCurve p T' Y γ') (hA : Records p γ γ' A.surface A.dots C)
    (hA₁ : Records p γ γ' A₁.surface A₁.dots C₁) (hA₂ : Records p γ γ' A₂.surface A₂.dots C₂)
    (he : IsBall e) (ha : 0 < a.2) (hb : b.2 < 0) (h : A.LooksLike e neck ∅)
    (h₁ : A₁.LooksLike e caps {a}) (h₂ : A₂.LooksLike e caps {b}) (ho₁ : A.AgreeOff A₁ e)
    (ho₂ : A.AgreeOff A₂ e) : CobEll.homMk C = CobEll.homMk C₁ + CobEll.homMk C₂ :=
  hA.apply_eq_add hp hX hY hA₁ hA₂ isLocal_homMk he ha hb h h₁ h₂ ho₁ ho₂

end ComparisonTheorems.WehrliEmbedded
