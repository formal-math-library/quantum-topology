/-
Composites of isomorphic decorated bordisms.
-/
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.CompositeHalves
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.RealisedEquivalence

/-!
# Composites of isomorphic bordisms

Isomorphisms of two pairs of decorated bordisms that fix the common end give an isomorphism of
the composites that on the two halves is the given one.

## Main results

* `FieldTheoryResults.RTDefect.exists_iso_union`: gluing isomorphisms of two parts, point by point.
* `FieldTheoryResults.RTDefect.exists_iso_comp`: isomorphisms of composites.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

section Union

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u} {R : StratifiedComplex L c'}
  {P₁ P₂ Q₁ Q₂ : StratifiedComplex L c} {f g : ℕ → ℕ}

/-- Isomorphisms that fix a marked complex send the common points of two parts to points with
equal coordinates. -/
theorem val_eq_of_fixes (hP : MeetAlong P₁ P₂ R.faces f) (hf : Set.InjOn f R.vertices)
    (hg : Set.InjOn g R.vertices) (hf₁ : ∀ s ∈ R.faces, s.image f ∈ P₁.faces)
    (hf₂ : ∀ s ∈ R.faces, s.image f ∈ P₂.faces) (hg₁ : ∀ s ∈ R.faces, s.image g ∈ Q₁.faces)
    (hg₂ : ∀ s ∈ R.faces, s.image g ∈ Q₂.faces) {a₁ : Iso P₁ Q₁} {a₂ : Iso P₂ Q₂}
    (k₁ : a₁.Fixes R.faces f g) (k₂ : a₂.Fixes R.faces f g) (y : P₁.Space) (z : P₂.Space)
    (h : y.1 = z.1) : (a₁.toHomeomorph y).1 = (a₂.toHomeomorph z).1 := by
  obtain ⟨t, ht, hts, -⟩ := hP.exists_image _ y.2.2.2.1
    (support_eq_of_val_eq y z h ▸ z.2.2.2.1)
  obtain ⟨x, hx⟩ := exists_markedPoint_eq hf hf₁ y ht hts.ge
  have hx' : markedPoint hf hf₂ x = z := Subtype.ext ((congrArg Subtype.val hx).trans h)
  rw [← hx, ← hx', iso_markedPoint a₁ k₁ hf hf₁ hg hg₁, iso_markedPoint a₂ k₂ hf hf₂ hg hg₂]
  rfl

/-- **Isomorphisms of two parts give one of the union**, point by point, which fixes what they
fix. -/
theorem exists_iso_union (hP : MeetAlong P₁ P₂ R.faces f) (hQ : MeetAlong Q₁ Q₂ R.faces g)
    (hf : Set.InjOn f R.vertices) (hg : Set.InjOn g R.vertices)
    (hf₁ : ∀ s ∈ R.faces, s.image f ∈ P₁.faces) (hf₂ : ∀ s ∈ R.faces, s.image f ∈ P₂.faces)
    (hg₁ : ∀ s ∈ R.faces, s.image g ∈ Q₁.faces) (hg₂ : ∀ s ∈ R.faces, s.image g ∈ Q₂.faces)
    (e₁ : Iso P₁ Q₁) (e₂ : Iso P₂ Q₂) (k₁ : e₁.Fixes R.faces f g) (k₂ : e₂.Fixes R.faces f g) :
    ∃ e : Iso (P₁.union P₂) (Q₁.union Q₂),
      (∀ y, e.toHomeomorph ((Sub.union_left P₁ P₂).point y) =
        (Sub.union_left Q₁ Q₂).point (e₁.toHomeomorph y)) ∧
      (∀ z, e.toHomeomorph ((Sub.union_right hP.label_eq hP.orient_eq).point z) =
        (Sub.union_right hQ.label_eq hQ.orient_eq).point (e₂.toHomeomorph z)) ∧
      ∀ B m m', e₂.Fixes B m m' → e.Fixes B m m' := by
  obtain ⟨e, he₁, he₂⟩ := exists_iso_of_cover (Sub.union_left P₁ P₂)
    (Sub.union_right hP.label_eq hP.orient_eq) (Sub.union_left Q₁ Q₂)
    (Sub.union_right hQ.label_eq hQ.orient_eq) e₁ e₂ (faces_union _ _).subset
    (faces_union _ _).subset (val_eq_of_fixes hP hf hg hf₁ hf₂ hg₁ hg₂ k₁ k₂)
    (val_eq_of_fixes (a₁ := e₁.symm) (a₂ := e₂.symm) hQ hg hf hg₁ hg₂ hf₁ hf₂ k₁.symm k₂.symm)
  refine ⟨e, he₁, he₂, fun B m m' h s hs w h0 h1 => ?_⟩
  obtain ⟨x, hx, hx'⟩ := h s hs w h0 h1
  exact ⟨(Sub.union_right hP.label_eq hP.orient_eq).point x, hx,
    (congrArg Subtype.val (he₂ x)).trans hx'⟩

end Union

variable {n : ℕ} {D : DefectData.{u} n} {M N K : DefectObj D} {W W' : DefectBordism M N}
  {V V' : DefectBordism N K}

open Prebordism

/-- Renamed by one map, an isomorphism acts as before and fixes what it fixed. -/
theorem exists_iso_renamed {c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}
    (e : Iso P Q) {f : ℕ → ℕ} (hP : Set.InjOn f P.vertices) (hQ : Set.InjOn f Q.vertices) :
    ∃ a : Iso (P.map f) (Q.map f),
      (∀ x, a.toHomeomorph (pushPoint hP x) = pushPoint hQ (e.toHomeomorph x)) ∧
      ∀ (R : StratifiedComplex L (c + 1)) (m m' : ℕ → ℕ), Set.InjOn m R.vertices →
        (∀ s ∈ R.faces, s.image m ∈ P.faces) → Set.InjOn m' R.vertices →
        (∀ s ∈ R.faces, s.image m' ∈ Q.faces) → e.Fixes R.faces m m' →
        a.Fixes R.faces (f ∘ m) (f ∘ m') := by
  obtain ⟨i, hi⟩ := exists_iso_map P hP
  obtain ⟨j, hj⟩ := exists_iso_map Q hQ
  have hi' : ∀ x, i.toHomeomorph x = pushPoint hP x := fun x => Subtype.ext (hi x)
  have hj' : ∀ x, j.toHomeomorph x = pushPoint hQ x := fun x => Subtype.ext (hj x)
  refine ⟨i.symm.trans (e.trans j), fun x => ?_, fun R m m' _ hm _ hm' h s hs w h0 h1 => ?_⟩
  · show j.toHomeomorph (e.toHomeomorph (i.toHomeomorph.symm (pushPoint hP x))) = _
    rw [← hi', Homeomorph.symm_apply_apply, hj']
  · obtain ⟨x, hx, hx'⟩ := h s hs w h0 h1
    refine ⟨i.toHomeomorph x, ?_, ?_⟩
    · rw [hi, hx]
      exact markPoint_markPoint fun v hv _ =>
        subset_vertexFinset (hm s hs) (mem_image_of_mem m hv)
    · show (j.toHomeomorph (e.toHomeomorph (i.toHomeomorph.symm (i.toHomeomorph x)))).1 = _
      rw [Homeomorph.symm_apply_apply, hj, hx']
      exact markPoint_markPoint fun v hv _ =>
        subset_vertexFinset (hm' s hs) (mem_image_of_mem m' hv)

/-- **Composites of isomorphic bordisms**: isomorphisms fixing the common end give an isomorphism
of the composites that restricts to them on the halves. -/
theorem exists_iso_comp (e₁ : Iso W.complex W'.complex) (e₂ : Iso V.complex V'.complex)
    (k₁ : e₁.Fixes N.complex.faces W.outMap W'.outMap)
    (k₂ : e₂.Fixes N.complex.faces V.inMap V'.inMap) :
    ∃ Θ : Iso (W.comp V).complex (W'.comp V').complex,
      (∀ p, Θ.toHomeomorph (leftPoint W V p) = leftPoint W' V' (e₁.toHomeomorph p)) ∧
      ∀ p, Θ.toHomeomorph (rightPoint W V p) = rightPoint W' V' (e₂.toHomeomorph p) := by
  classical
  have hW := W.hasEnds
  have hV := V.hasEnds
  have hW' := W'.hasEnds
  have hV' := V'.hasEnds
  have hN := hasEnds_cylinder N
  obtain ⟨a, hap, ha⟩ := exists_iso_renamed e₁ (injOn_three W.complex.vertices)
    (injOn_three W'.complex.vertices)
  obtain ⟨b, hbp, hb⟩ := exists_iso_renamed e₂ (injOn_three_add_two V.complex.vertices)
    (injOn_three_add_two V'.complex.vertices)
  obtain ⟨ec, hci, hco⟩ := IsoRelEnds.refl hN
  obtain ⟨m, hm⟩ := exists_fixes_map ec (injOn_collarMap (W := W.toPrebordism)
    (V := V.toPrebordism) hW hV) (injOn_collarMap (W := W'.toPrebordism)
    (V := V'.toPrebordism) hW' hV')
  have hlow : ∀ (W : DefectBordism M N) (V : DefectBordism N K), (fun v =>
      collarMap W.toPrebordism V.toPrebordism (3 * v)) = fun v => 3 * W.outMap v :=
    fun W V => funext fun v => by
      rw [collarMap_low _ _ (by omega), show 3 * v / 3 = v by omega]
      rfl
  have hhigh : ∀ (W : DefectBordism M N) (V : DefectBordism N K), (fun v =>
      collarMap W.toPrebordism V.toPrebordism (3 * v + 2)) = fun v => 3 * V.inMap v + 2 :=
    fun W V => funext fun v => collarMap_three_mul_add_two _ _ v
  have hml : m.Fixes N.complex.faces (fun v => 3 * W.outMap v) fun v => 3 * W'.outMap v := by
    rw [← hlow W V, ← hlow W' V']
    exact hm _ _ _ hci
  have hmh : m.Fixes N.complex.faces (fun v => 3 * V.inMap v + 2)
      fun v => 3 * V'.inMap v + 2 := by
    rw [← hhigh W V, ← hhigh W' V']
    exact hm _ _ _ hco
  have hak : a.Fixes N.complex.faces (fun v => 3 * W.outMap v) fun v => 3 * W'.outMap v :=
    ha _ _ _ W.injOn_out (image_outMap_mem_faces W) W'.injOn_out (image_outMap_mem_faces W') k₁
  have hbk : b.Fixes N.complex.faces (fun v => 3 * V.inMap v + 2)
      fun v => 3 * V'.inMap v + 2 :=
    hb _ _ _ V.injOn_in (image_inMap_mem_faces V) V'.injOn_in (image_inMap_mem_faces V') k₂
  have hoi : ∀ (W : DefectBordism M N), Set.InjOn (fun v => 3 * W.outMap v) N.complex.vertices :=
    fun W => (injOn_three Set.univ).comp W.injOn_out (Set.mapsTo_univ _ _)
  have hii : ∀ (V : DefectBordism N K),
      Set.InjOn (fun v => 3 * V.inMap v + 2) N.complex.vertices :=
    fun V => (injOn_three_add_two Set.univ).comp V.injOn_in (Set.mapsTo_univ _ _)
  have hoW : ∀ (W : DefectBordism M N), ∀ s ∈ N.complex.faces,
      s.image (fun v => 3 * W.outMap v) ∈ (W.complex.map (3 * ·)).faces := fun W s hs =>
    (mem_faces_map (injOn_three _)).2
      ⟨_, image_outMap_mem_faces W _ hs, by rw [image_image]; rfl⟩
  have hiV : ∀ (V : DefectBordism N K), ∀ s ∈ N.complex.faces,
      s.image (fun v => 3 * V.inMap v + 2) ∈ (V.complex.map (3 * · + 2)).faces := fun V s hs =>
    (mem_faces_map (injOn_three_add_two _)).2
      ⟨_, image_inMap_mem_faces V _ hs, by rw [image_image]; rfl⟩
  have hoC : ∀ (W : DefectBordism M N) (V : DefectBordism N K), ∀ s ∈ N.complex.faces,
      s.image (fun v => 3 * W.outMap v) ∈
        ((prism N.complex).map (collarMap W.toPrebordism V.toPrebordism)).faces :=
    fun W V s hs => (mem_faces_map (injOn_collarMap W.hasEnds V.hasEnds)).2
      ⟨_, image_in_mem_faces hN hs, by
        rw [image_image]
        exact image_congr fun v _ => congrFun (hlow W V) v⟩
  have hiC : ∀ (W : DefectBordism M N) (V : DefectBordism N K), ∀ s ∈ N.complex.faces,
      s.image (fun v => 3 * V.inMap v + 2) ∈
        ((prism N.complex).map (collarMap W.toPrebordism V.toPrebordism)).faces :=
    fun W V s hs => (mem_faces_map (injOn_collarMap W.hasEnds V.hasEnds)).2
      ⟨_, image_out_mem_faces hN hs, by
        rw [image_image]
        exact image_congr fun v _ => congrFun (hhigh W V) v⟩
  obtain ⟨u, hua, -, hu⟩ := exists_iso_union (meet_left (W := W.toPrebordism)
    (V := V.toPrebordism) hW hV) (meet_left (W := W'.toPrebordism) (V := V'.toPrebordism) hW' hV')
    (hoi W) (hoi W') (hoW W) (hoC W V) (hoW W') (hoC W' V') a m hak hml
  obtain ⟨Θ, hΘu, hΘb, -⟩ := exists_iso_union (meet_right (W := W.toPrebordism)
    (V := V.toPrebordism) hW hV) (meet_right (W := W'.toPrebordism) (V := V'.toPrebordism) hW' hV')
    (hii V) (hii V') (fun s hs => by rw [faces_union]; exact Or.inr (hiC W V s hs)) (hiV V)
    (fun s hs => by rw [faces_union]; exact Or.inr (hiC W' V' s hs)) (hiV V') u b
    (hu _ _ _ hmh) hbk
  refine ⟨Θ, fun p => ?_, fun p => ?_⟩
  · exact (hΘu ((Sub.union_left _ _).point (pushPoint (injOn_three _) p))).trans
      (congrArg (Sub.point _) ((hua _).trans (congrArg (Sub.point _) (hap p))))
  · exact (hΘb (pushPoint (injOn_three_add_two _) p)).trans (congrArg (Sub.point _) (hbp p))

end FieldTheoryResults.RTDefect

end
