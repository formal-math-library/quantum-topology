/-
The theory that vanishes on every occurrence of one surface label.
-/
import Canon.DefectTQFT.Bord.Category
import Canon.DefectTQFT.RTDefect.Theory
import Canon.Lemmas.DefectTQFT.Bord.Invariants
import Canon.Lemmas.DefectTQFT.RTDefect.EmptyModels
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# The theory that avoids one label

A surface without the label `x` gets the line and one with it the zero space; a cobordism without
the label acts by the identity and every other one by zero.

## Main definitions

* `DefectTQFT.RTDefect.avoidingTheory k x`: this theory.
-/

open CategoryTheory MonoidalCategory CategoryTheory.Limits

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

open StratifiedComplex

variable {D : DefectData.{u} 3}

/-- The label `x` of surfaces occurs in the complex. -/
def Occurs {c : ℕ} (x : D.Label 2) (P : StratifiedComplex D.Label c) : Prop :=
  ∃ s, P.label s = some ⟨2, x⟩

variable {x : D.Label 2} {M N L : DefectObj D}

/-- A label of any renamed complex is one of the complex. -/
theorem occurs_of_map {c : ℕ} {P : StratifiedComplex D.Label c} {f : ℕ → ℕ}
    (h : Occurs x (P.map f)) : Occurs x P := by
  obtain ⟨s, hs⟩ := h
  change (if _ then _ else none) = _ at hs
  split_ifs at hs
  exact ⟨_, hs⟩

/-- A label of a union is one of the parts. -/
theorem occurs_of_union {c : ℕ} {P Q : StratifiedComplex D.Label c} (h : Occurs x (P.union Q)) :
    Occurs x P ∨ Occurs x Q := by
  obtain ⟨s, hs⟩ := h
  exact (exists_label_of_union hs).imp (fun h => ⟨s, h⟩) fun h => ⟨s, h⟩

/-- A label of a prism is one of its base. -/
theorem occurs_of_prism {P : StratifiedComplex D.Label 1}
    (h : Occurs x (Prebordism.prism P)) : Occurs x P := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, (label_prism hs).2⟩

/-- A label of a composite is one of the parts. -/
theorem occurs_of_comp {W : Prebordism M N} {V : Prebordism N L}
    (h : Occurs x (W.comp V).complex) :
    Occurs x W.complex ∨ Occurs x N.complex ∨ Occurs x V.complex := by
  rcases occurs_of_union h with h | h
  · rcases occurs_of_union h with h | h
    · exact Or.inl (occurs_of_map h)
    · exact Or.inr (Or.inl (occurs_of_prism (occurs_of_map h)))
  · exact Or.inr (Or.inr (occurs_of_map h))

/-- A label of a collared bordism is one of it or of its ends. -/
theorem occurs_of_collared {W : Prebordism M N} (h : Occurs x W.collared.complex) :
    Occurs x M.complex ∨ Occurs x W.complex ∨ Occurs x N.complex := by
  rcases occurs_of_comp h with h | h | h
  · rcases occurs_of_comp h with h | h | h
    · exact Or.inl (occurs_of_prism h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr (occurs_of_prism h))

/-- The labels of the first part occur in a composite. -/
theorem Occurs.comp_left {W : Prebordism M N} {V : Prebordism N L} (hW : W.HasEnds)
    (hV : V.HasEnds) (h : Occurs x W.complex) : Occurs x (W.comp V).complex := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, (Prebordism.label_comp_left hW hV (mem_faces.2 (by rw [hs]; rfl))).trans hs⟩

/-- The labels of the second part occur in a composite. -/
theorem Occurs.comp_right {W : Prebordism M N} {V : Prebordism N L} (hW : W.HasEnds)
    (hV : V.HasEnds) (h : Occurs x V.complex) : Occurs x (W.comp V).complex := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, (Prebordism.label_comp_right hW hV (mem_faces.2 (by rw [hs]; rfl))).trans hs⟩

/-- The labels of a bordism occur in the collared one. -/
theorem Occurs.collared {W : Prebordism M N} (hW : W.HasEnds) (h : Occurs x W.complex) :
    Occurs x W.collared.complex :=
  (h.comp_right (Prebordism.hasEnds_cylinder M) hW).comp_left
    ((Prebordism.hasEnds_cylinder M).comp hW) (Prebordism.hasEnds_cylinder N)

/-- A label of the incoming end occurs in the bordism. -/
theorem Occurs.of_in (W : DefectBordism M N) (h : Occurs x M.complex) : Occurs x W.complex := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, (W.label_in s (mem_faces.2 (by rw [hs]; rfl))).trans hs⟩

/-- A label of the outgoing end occurs in the bordism. -/
theorem Occurs.of_out (W : DefectBordism M N) (h : Occurs x N.complex) : Occurs x W.complex := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, (W.label_out s (mem_faces.2 (by rw [hs]; rfl))).trans hs⟩

/-- The labels of a bordism isomorphic to another one after collaring. -/
theorem occurs_of_isoRelEnds {W V : Prebordism M N} (hW : W.HasEnds)
    (e : W.collared.IsoRelEnds V.collared) (h : Occurs x W.complex) :
    Occurs x M.complex ∨ Occurs x V.complex ∨ Occurs x N.complex := by
  obtain ⟨e, -, -⟩ := e
  obtain ⟨s, hs⟩ := h.collared hW
  exact occurs_of_collared (e.exists_label_eq hs)

/-- The labels of a bordism to which another one is isomorphic after collaring. -/
theorem occurs_of_isoRelEnds_symm {W : DefectBordism M N} {V : Prebordism M N} (hV : V.HasEnds)
    (e : W.toPrebordism.collared.IsoRelEnds V.collared) (h : Occurs x V.complex) :
    Occurs x W.complex := by
  obtain ⟨e, -, -⟩ := e
  obtain ⟨s, hs⟩ := h.collared hV
  rcases occurs_of_collared (e.symm.exists_label_eq hs) with h | h | h
  · exact h.of_in W
  · exact h
  · exact h.of_out W

namespace DefectSurface

/-- An empty surface has no label. -/
theorem IsEmptySurface.not_occurs {U : DefectSurface D} (h : U.IsEmptySurface) :
    ¬ Occurs x U.shape.complex := by
  rintro ⟨s, hs⟩
  have : IsEmpty U.surface.carrier := by
    have h' : U.toExtendedSurface = BordismB.ExtendedSurface.empty := h
    change IsEmpty U.toExtendedSurface.surface.carrier
    rw [h']
    exact BordismB.ExtendedSurface.isEmpty_surface_empty
  obtain ⟨-, -, hfaces, hrange, -⟩ := U.isRealisation
  have hf : s ∈ U.shape.complex.faces := mem_faces.2 (by rw [hs]; rfl)
  obtain ⟨w, hw⟩ := nonempty_of_mem_faces hf
  obtain ⟨i, -⟩ := hrange s hf (Finset.mem_coe.2 hw)
  exact this.false (U.triangulation.toHomeomorph ⟨fun j => if j = i then 1 else 0,
    Set.mem_biUnion (U.triangulation.singleton_mem i)
      ⟨⟨fun j => by dsimp only; split_ifs <;> norm_num, by simp⟩, fun j hj => by
        simp [Finset.notMem_singleton.1 hj]⟩⟩)

/-- The labels of a disjoint union are those of the parts. -/
theorem IsSum.occurs_iff {S T U : DefectSurface D} (h : IsSum S T U) :
    Occurs x U.shape.complex ↔ Occurs x S.shape.complex ∨ Occurs x T.shape.complex := by
  obtain ⟨_, _, _, rfl, -⟩ := h
  constructor
  · exact fun h => (occurs_of_union h).imp occurs_of_map occurs_of_map
  · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
    · refine ⟨s.image (2 * ·), ?_⟩
      change (_ : Option _).or _ = _
      rw [label_map_image (injOn_two_mul _) (subset_vertexFinset (mem_faces.2 (by rw [hs]; rfl))),
        hs, Option.some_or]
    · refine ⟨s.image (2 * · + 1), ?_⟩
      have hf : s ∈ T.shape.complex.faces := mem_faces.2 (by rw [hs]; rfl)
      have hnone : (S.shape.complex.map (2 * ·)).label (s.image (2 * · + 1)) = none := by
        refine Option.not_isSome_iff_eq_none.1 fun h' => ?_
        obtain ⟨t, -, ht⟩ := exists_of_mem_faces_map (P := S.shape.complex) (f := (2 * ·)) h'
        obtain ⟨w, hw⟩ := nonempty_of_mem_faces hf
        have := Finset.mem_image_of_mem (2 * · + 1) hw
        rw [← ht, Finset.mem_image] at this
        obtain ⟨p, -, hp⟩ := this
        omega
      change (_ : Option _).or _ = _
      rw [hnone, Option.none_or, label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hf),
        hs]

end DefectSurface

open DefectSurface

variable (k : Type v) [Field k] (x)

open Classical in
/-- The line where `x` does not occur and the zero space elsewhere. -/
def avoidingObj (S : DefectSurface D) : ModuleCat.{v} k :=
  if Occurs x S.shape.complex then ModuleCat.of k PUnit.{v + 1} else 𝟙_ (ModuleCat.{v} k)

variable {k} {x}

/-- Without the label the space is the line. -/
def avoidingLine {S : DefectSurface D} (h : ¬ Occurs x S.shape.complex) :
    avoidingObj x k S ≅ 𝟙_ (ModuleCat.{v} k) :=
  eqToIso (if_neg h)

/-- With the label the space is zero. -/
theorem isZero_avoidingObj {S : DefectSurface D} (h : Occurs x S.shape.complex) :
    IsZero (avoidingObj x k S) := by
  rw [avoidingObj, if_pos h]
  exact ModuleCat.isZero_of_subsingleton _

/-- The product with a zero space is zero. -/
theorem isZero_tensor {A B : ModuleCat.{v} k} (h : IsZero A ∨ IsZero B) : IsZero (A ⊗ B) := by
  rw [IsZero.iff_id_eq_zero, ← id_tensorHom_id]
  rcases h with h | h
  · rw [(IsZero.iff_id_eq_zero A).1 h, MonoidalPreadditive.zero_tensor]
  · rw [(IsZero.iff_id_eq_zero B).1 h, MonoidalPreadditive.tensor_zero]

open Classical in
/-- The identity without the label and zero with it. -/
def avoidingMap {S T : DefectSurface D} (W : DefectCobordism S T) :
    avoidingObj x k S ⟶ avoidingObj x k T :=
  if h : Occurs x W.shape.complex then 0
  else (avoidingLine fun h' => h (h'.of_in W.shape)).hom ≫
    (avoidingLine fun h' => h (h'.of_out W.shape)).inv

/-- A cobordism without the label acts by the identity. -/
theorem avoidingMap_of_not {S T : DefectSurface D} {W : DefectCobordism S T}
    (h : ¬ Occurs x W.shape.complex) :
    avoidingMap (k := k) W = (avoidingLine fun h' => h (h'.of_in W.shape)).hom ≫
      (avoidingLine fun h' => h (h'.of_out W.shape)).inv :=
  dif_neg h

/-- A cobordism with the label acts by zero. -/
theorem avoidingMap_of {S T : DefectSurface D} {W : DefectCobordism S T}
    (h : Occurs x W.shape.complex) : avoidingMap (x := x) (k := k) W = 0 :=
  dif_pos h

open Classical in
/-- The isomorphism of a disjoint union. -/
def avoidingμ {S T U : DefectSurface D} (h : IsSum S T U) :
    avoidingObj x k S ⊗ avoidingObj x k T ≅ avoidingObj x k U :=
  if hU : Occurs x U.shape.complex then
    (isZero_tensor (((h.occurs_iff).1 hU).imp isZero_avoidingObj isZero_avoidingObj)).iso
      (isZero_avoidingObj hU)
  else ((avoidingLine fun h' => hU (h.occurs_iff.2 (Or.inl h'))) ⊗ᵢ
    (avoidingLine fun h' => hU (h.occurs_iff.2 (Or.inr h')))) ≪≫ λ_ _ ≪≫ (avoidingLine hU).symm

/-- Without the label the isomorphism is the unitor. -/
theorem avoidingμ_of_not {S T U : DefectSurface D} (h : IsSum S T U)
    (hS : ¬ Occurs x S.shape.complex) (hT : ¬ Occurs x T.shape.complex) :
    (avoidingμ (x := x) (k := k) h).hom =
      ((avoidingLine hS).hom ⊗ₘ (avoidingLine hT).hom) ≫ (λ_ _).hom ≫
        (avoidingLine fun hU => (h.occurs_iff.1 hU).elim hS hT).inv := by
  rw [avoidingμ, dif_neg fun hU => (h.occurs_iff.1 hU).elim hS hT]
  simp

section Lines

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {A B C P Q R R' : V}

/-- Products of lines associate. -/
theorem lines_assoc (a : A ≅ 𝟙_ V) (b : B ≅ 𝟙_ V) (c : C ≅ 𝟙_ V) (p : P ≅ 𝟙_ V) (q : Q ≅ 𝟙_ V)
    (r : R ≅ 𝟙_ V) (r' : R' ≅ 𝟙_ V) :
    ((a.hom ⊗ₘ b.hom) ≫ (λ_ _).hom ≫ p.inv) ▷ C ≫ ((p.hom ⊗ₘ c.hom) ≫ (λ_ _).hom ≫ r.inv) ≫
        r.hom ≫ r'.inv =
      (α_ A B C).hom ≫ A ◁ ((b.hom ⊗ₘ c.hom) ≫ (λ_ _).hom ≫ q.inv) ≫
        (a.hom ⊗ₘ q.hom) ≫ (λ_ _).hom ≫ r'.inv := by
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]
  have e1 : ((a.hom ⊗ₘ b.hom) ≫ (λ_ (𝟙_ V)).hom) ⊗ₘ c.hom =
      ((a.hom ⊗ₘ b.hom) ⊗ₘ c.hom) ≫ ((λ_ (𝟙_ V)).hom ▷ 𝟙_ V) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have e2 : a.hom ⊗ₘ ((b.hom ⊗ₘ c.hom) ≫ (λ_ (𝟙_ V)).hom) =
      (a.hom ⊗ₘ (b.hom ⊗ₘ c.hom)) ≫ (𝟙_ V ◁ (λ_ (𝟙_ V)).hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [e1, e2, Category.assoc, Category.assoc, ← associator_naturality_assoc]
  monoidal

/-- A line is a unit on the left. -/
theorem lines_left (a : A ≅ 𝟙_ V) (b : B ≅ 𝟙_ V) (r : R ≅ 𝟙_ V) :
    (λ_ B).hom = a.inv ▷ B ≫ ((a.hom ⊗ₘ b.hom) ≫ (λ_ _).hom ≫ r.inv) ≫ r.hom ≫ b.inv := by
  rw [← cancel_epi (𝟙_ V ◁ b.inv)]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]
  simp [id_tensorHom]

/-- A line is a unit on the right. -/
theorem lines_right (a : A ≅ 𝟙_ V) (b : B ≅ 𝟙_ V) (r : R ≅ 𝟙_ V) :
    (ρ_ B).hom = B ◁ a.inv ≫ ((b.hom ⊗ₘ a.hom) ≫ (λ_ _).hom ≫ r.inv) ≫ r.hom ≫ b.inv := by
  rw [← cancel_epi (b.inv ▷ 𝟙_ V)]
  simp only [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]
  simp [tensorHom_id, unitors_equal]

/-- Lines commute. -/
theorem lines_braided [BraidedCategory V] (a : A ≅ 𝟙_ V) (b : B ≅ 𝟙_ V) (r : R ≅ 𝟙_ V)
    (r' : R' ≅ 𝟙_ V) :
    ((a.hom ⊗ₘ b.hom) ≫ (λ_ _).hom ≫ r.inv) ≫ r.hom ≫ r'.inv =
      (β_ A B).hom ≫ (b.hom ⊗ₘ a.hom) ≫ (λ_ _).hom ≫ r'.inv := by
  rw [← BraidedCategory.braiding_naturality_assoc]
  simp [unitors_equal, unitors_inv_equal]

end Lines

variable (k) (x)

/-- **The theory that avoids `x`**: the line and the identity where `x` does not occur, and zero
where it does. -/
def avoidingTheory : DefectTheory k D where
  obj := avoidingObj x k
  map := avoidingMap
  μ := avoidingμ
  ε h := (avoidingLine h.not_occurs).symm
  map_comp {S T U} W W' X h := by
    have h' : X.shape.toPrebordism.collared.IsoRelEnds
        (W.shape.toPrebordism.comp W'.shape.toPrebordism).collared := h.2
    have hc := W.shape.hasEnds.comp W'.shape.hasEnds
    by_cases hW : Occurs x W.shape.complex
    · rw [avoidingMap_of hW, zero_comp, avoidingMap_of]
      exact occurs_of_isoRelEnds_symm hc h'
        (hW.comp_left (W := W.shape.toPrebordism) (V := W'.shape.toPrebordism) W.shape.hasEnds
          W'.shape.hasEnds)
    by_cases hW' : Occurs x W'.shape.complex
    · rw [avoidingMap_of hW', comp_zero, avoidingMap_of]
      exact occurs_of_isoRelEnds_symm hc h'
        (hW'.comp_right (W := W.shape.toPrebordism) (V := W'.shape.toPrebordism) W.shape.hasEnds
          W'.shape.hasEnds)
    have hX : ¬ Occurs x X.shape.complex := fun hX => by
      rcases occurs_of_isoRelEnds X.shape.hasEnds h' hX with h | h | h
      · exact hW (h.of_in W.shape)
      · rcases occurs_of_comp h with h | h | h
        exacts [hW h, hW (h.of_out W.shape), hW' h]
      · exact hW' (h.of_out W'.shape)
    rw [avoidingMap_of_not hW, avoidingMap_of_not hW', avoidingMap_of_not hX]
    simp
  map_congr {S T} W W' h := by
    have key : ∀ {V V' : DefectCobordism S T}, V.IsEquivalent V' →
        Occurs x V.shape.complex → Occurs x V'.shape.complex := fun {V V'} h hV => by
      rcases occurs_of_isoRelEnds V.shape.hasEnds h.1 hV with h' | h' | h'
      exacts [h'.of_in V'.shape, h', h'.of_out V'.shape]
    by_cases hW : Occurs x W.shape.complex
    · rw [avoidingMap_of hW, avoidingMap_of (key h hW)]
    · have hW' : ¬ Occurs x W'.shape.complex := fun h' => hW (key
        (show W'.IsEquivalent W from ⟨Prebordism.IsoRelEnds.symm h.1, h.2.symm⟩) h')
      rw [avoidingMap_of_not hW, avoidingMap_of_not hW']
  map_id S I h := by
    by_cases hS : Occurs x S.shape.complex
    · exact (isZero_avoidingObj hS).eq_of_src _ _
    · have hI : ¬ Occurs x I.shape.complex := fun hI => by
        rcases occurs_of_isoRelEnds I.shape.hasEnds h.2 hI with h' | h' | h'
        exacts [hS h', hS (occurs_of_prism h'), hS h']
      rw [avoidingMap_of_not hI]
      exact Iso.hom_inv_id _
  μ_natural {S S' T T' U U'} hU hU' W W' X h := by
    by_cases hsrc : Occurs x S.shape.complex ∨ Occurs x T.shape.complex
    · exact (isZero_tensor (hsrc.imp isZero_avoidingObj isZero_avoidingObj)).eq_of_src _ _
    obtain ⟨hS, hT⟩ := not_or.1 hsrc
    by_cases htgt : Occurs x S'.shape.complex ∨ Occurs x T'.shape.complex
    · exact (isZero_avoidingObj (hU'.occurs_iff.2 htgt)).eq_of_tgt _ _
    obtain ⟨hS', hT'⟩ := not_or.1 htgt
    have hiff : Occurs x X.shape.complex ↔
        Occurs x W.shape.complex ∨ Occurs x W'.shape.complex := by
      constructor
      · intro hX
        rcases occurs_of_isoRelEnds X.shape.hasEnds h.2 hX with h' | h' | h'
        · exact ((hU.occurs_iff.1 h').elim hS hT).elim
        · exact (occurs_of_union h').imp occurs_of_map occurs_of_map
        · exact ((hU'.occurs_iff.1 h').elim hS' hT').elim
      · obtain ⟨_, _, _, rfl, -⟩ := hU
        obtain ⟨_, _, _, rfl, -⟩ := hU'
        intro hW
        refine occurs_of_isoRelEnds_symm (W.shape.hasEnds.tensor W'.shape.hasEnds) h.2 ?_
        rcases hW with ⟨s, hs⟩ | ⟨s, hs⟩
        · refine ⟨s.image (2 * ·), ?_⟩
          change Option.or ((W.shape.complex.map (2 * ·)).label (s.image (2 * ·)))
            ((W'.shape.complex.map (2 * · + 1)).label (s.image (2 * ·))) = _
          rw [label_map_image (injOn_two_mul _)
            (subset_vertexFinset (mem_faces.2 (by rw [hs]; rfl))), hs, Option.some_or]
        · refine ⟨s.image (2 * · + 1), ?_⟩
          have hf : s ∈ W'.shape.complex.faces := mem_faces.2 (by rw [hs]; rfl)
          have hnone : (W.shape.complex.map (2 * ·)).label (s.image (2 * · + 1)) = none := by
            refine Option.not_isSome_iff_eq_none.1 fun h' => ?_
            obtain ⟨t, -, ht⟩ := exists_of_mem_faces_map (P := W.shape.complex) (f := (2 * ·)) h'
            obtain ⟨w, hw⟩ := nonempty_of_mem_faces hf
            have := Finset.mem_image_of_mem (2 * · + 1) hw
            rw [← ht, Finset.mem_image] at this
            obtain ⟨p, -, hp⟩ := this
            omega
          change Option.or ((W.shape.complex.map (2 * ·)).label (s.image (2 * · + 1)))
            ((W'.shape.complex.map (2 * · + 1)).label (s.image (2 * · + 1))) = _
          rw [hnone, Option.none_or,
            label_map_image (injOn_two_mul_add_one _) (subset_vertexFinset hf), hs]
    by_cases hW : Occurs x W.shape.complex ∨ Occurs x W'.shape.complex
    · rw [avoidingMap_of (hiff.2 hW), comp_zero]
      rcases hW with hW | hW <;> rw [avoidingMap_of hW] <;> simp
    obtain ⟨hW₁, hW₂⟩ := not_or.1 hW
    rw [avoidingMap_of_not hW₁, avoidingMap_of_not hW₂, avoidingMap_of_not (mt hiff.1 hW),
      avoidingμ_of_not hU hS hT, avoidingμ_of_not hU' hS' hT']
    simp [tensorHom_comp_tensorHom_assoc]
  associativity {R S T RS ST L L'} hRS hL hST hL' A hA := by
    by_cases hsrc : (Occurs x R.shape.complex ∨ Occurs x S.shape.complex) ∨ Occurs x T.shape.complex
    · exact (isZero_tensor (hsrc.imp (fun h => isZero_tensor (h.imp isZero_avoidingObj
        isZero_avoidingObj)) isZero_avoidingObj)).eq_of_src _ _
    obtain ⟨hR', hT⟩ := not_or.1 hsrc
    obtain ⟨hR, hS⟩ := not_or.1 hR'
    have hRS' : ¬ Occurs x RS.shape.complex := fun h => (hRS.occurs_iff.1 h).elim hR hS
    have hST' : ¬ Occurs x ST.shape.complex := fun h => (hST.occurs_iff.1 h).elim hS hT
    have hA' : ¬ Occurs x A.shape.complex := fun h => by
      rcases occurs_of_isoRelEnds A.shape.hasEnds hA.2 h with h | h | h
      · exact (hL.occurs_iff.1 h).elim hRS' hT
      · exact (hL.occurs_iff.1 (occurs_of_prism h)).elim hRS' hT
      · exact (hL'.occurs_iff.1 h).elim hR hST'
    rw [avoidingμ_of_not hRS hR hS, avoidingμ_of_not hL hRS' hT, avoidingμ_of_not hST hS hT,
      avoidingμ_of_not hL' hR hST', avoidingMap_of_not hA']
    exact lines_assoc _ _ _ _ _ _ _
  left_unitality {E S U} hE hU A hA := by
    by_cases hS : Occurs x S.shape.complex
    · exact (isZero_avoidingObj hS).eq_of_tgt _ _
    have hA' : ¬ Occurs x A.shape.complex := fun h => by
      rcases occurs_of_isoRelEnds A.shape.hasEnds hA.2 h with h | h | h
      exacts [(hU.occurs_iff.1 h).elim hE.not_occurs hS,
        (hU.occurs_iff.1 (occurs_of_prism h)).elim hE.not_occurs hS, hS h]
    rw [avoidingμ_of_not hU hE.not_occurs hS, avoidingMap_of_not hA']
    exact lines_left _ _ _
  right_unitality {E S U} hE hU A hA := by
    by_cases hS : Occurs x S.shape.complex
    · exact (isZero_avoidingObj hS).eq_of_tgt _ _
    have hA' : ¬ Occurs x A.shape.complex := fun h => by
      rcases occurs_of_isoRelEnds A.shape.hasEnds hA.2 h with h | h | h
      exacts [(hU.occurs_iff.1 h).elim hS hE.not_occurs,
        (hU.occurs_iff.1 (occurs_of_prism h)).elim hS hE.not_occurs, hS h]
    rw [avoidingμ_of_not hU hS hE.not_occurs, avoidingMap_of_not hA']
    exact lines_right _ _ _
  braided {S T U U'} hU hU' B hB := by
    by_cases hsrc : Occurs x S.shape.complex ∨ Occurs x T.shape.complex
    · exact (isZero_tensor (hsrc.imp isZero_avoidingObj isZero_avoidingObj)).eq_of_src _ _
    obtain ⟨hS, hT⟩ := not_or.1 hsrc
    have hB' : ¬ Occurs x B.shape.complex := fun h => by
      rcases occurs_of_isoRelEnds B.shape.hasEnds hB.2 h with h | h | h
      exacts [(hU.occurs_iff.1 h).elim hS hT, (hU.occurs_iff.1 (occurs_of_prism h)).elim hS hT,
        (hU'.occurs_iff.1 h).elim hT hS]
    rw [avoidingμ_of_not hU hS hT, avoidingμ_of_not hU' hT hS, avoidingMap_of_not hB']
    exact lines_braided _ _ _ _
  finite S := by
    by_cases hS : Occurs x S.shape.complex
    · rw [avoidingObj, if_pos hS]
      exact Module.Finite.of_surjective (0 : k →ₗ[k] PUnit.{v + 1}) fun _ => ⟨0, rfl⟩
    · rw [avoidingObj, if_neg hS]
      exact Module.Finite.self k

end DefectTQFT.RTDefect

end
