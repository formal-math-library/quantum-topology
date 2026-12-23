/-
What equivalent bordisms share.
-/
import Canon.Lemmas.DefectTQFT.Bord.SupportPoints
import Canon.Lemmas.DefectTQFT.Bord.Validity
import Canon.Lemmas.DefectTQFT.Bord.StructureMaps
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue

/-!
# Invariants of bordisms up to equivalence

* `DefectTQFT.StratifiedComplex.exists_label_of_union`: a label of a union is one of the parts.
* `DefectTQFT.Prebordism.exists_label_of_collarEquiv`: related bordisms have the same labels away
  from those of their ends.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- A label of a union is one of the parts. -/
theorem exists_label_of_union {s : Finset ℕ} {x : Σ i, L i}
    (hs : (P.union Q).label s = some x) : P.label s = some x ∨ Q.label s = some x := by
  change (P.label s).or (Q.label s) = some x at hs
  cases h : P.label s with
  | none => exact Or.inr (by rwa [h, Option.none_or] at hs)
  | some y => exact Or.inl (by rwa [h, Option.some_or] at hs)

/-- A label of a renamed complex is one of the complex. -/
theorem exists_label_of_map {f : ℕ → ℕ} (hf : Set.InjOn f P.vertices) {t : Finset ℕ}
    {x : Σ i, L i} (ht : (P.map f).label t = some x) : ∃ s, P.label s = some x := by
  obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map (P := P) (f := f) (t := t)
    (by rw [mem_faces, ht]; rfl)
  exact ⟨s, by rwa [label_map_image hf (subset_vertexFinset hs)] at ht⟩

end StratifiedComplex

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n} {M N P : DefectObj D}

namespace Prebordism

/-- A label of a composite is one of the parts or of their common end. -/
theorem exists_label_of_comp {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) {s : Finset ℕ} {x : Σ i, D.Label i}
    (hs : (W.comp V).complex.label s = some x) :
    (∃ t, W.complex.label t = some x) ∨ (∃ t, N.complex.label t = some x) ∨
      ∃ t, V.complex.label t = some x := by
  rcases exists_label_of_union hs with h | h
  · rcases exists_label_of_union h with h | h
    · exact Or.inl (exists_label_of_map (injOn_three _) h)
    · obtain ⟨t, ht⟩ := exists_label_of_map (injOn_collarMap hW hV) h
      exact Or.inr (Or.inl ⟨_, (label_prism ht).2⟩)
  · exact Or.inr (Or.inr (exists_label_of_map (injOn_three_add_two _) h))

/-- The labels of the first part occur in a composite. -/
theorem label_comp_left {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) {s : Finset ℕ} (hs : s ∈ W.complex.faces) :
    (W.comp V).complex.label (s.image (3 * ·)) = W.complex.label s := by
  rw [(subs_comp hW hV).1.label_eq _ ((mem_faces_map (injOn_three _)).2 ⟨s, hs, rfl⟩),
    label_map_image (injOn_three _) (subset_vertexFinset hs)]

/-- The labels of the second part occur in a composite. -/
theorem label_comp_right {W : Prebordism M N} {V : Prebordism N P} (hW : W.HasEnds)
    (hV : V.HasEnds) {s : Finset ℕ} (hs : s ∈ V.complex.faces) :
    (W.comp V).complex.label (s.image (3 * · + 2)) = V.complex.label s := by
  rw [(subs_comp hW hV).2.2.label_eq _ ((mem_faces_map (injOn_three_add_two _)).2 ⟨s, hs, rfl⟩),
    label_map_image (injOn_three_add_two _) (subset_vertexFinset hs)]

/-- Related bordisms have the same labels, up to those of the ends. -/
theorem exists_label_of_collarEquiv {W V : Prebordism M N} (hW : W.HasEnds) (hV : V.HasEnds)
    (h : W.CollarEquiv V) {s : Finset ℕ} {x : Σ i, D.Label i}
    (hs : W.complex.label s = some x) :
    (∃ t, V.complex.label t = some x) ∨ (∃ t, M.complex.label t = some x) ∨
      ∃ t, N.complex.label t = some x := by
  obtain ⟨e, -, -⟩ := h
  have hM := hasEnds_cylinder M
  have hN := hasEnds_cylinder N
  have hf : s ∈ W.complex.faces := by rw [mem_faces, hs]; rfl
  have h2 := label_comp_right hM hW hf
  rw [hs] at h2
  have h1 := label_comp_left (hM.comp hW) hN (s := s.image (3 * · + 2))
    (by rw [mem_faces, h2]; rfl)
  obtain ⟨t, ht⟩ := e.exists_label_eq (h1.trans h2)
  rcases exists_label_of_comp (hM.comp hV) hN ht with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · rcases exists_label_of_comp hM hV ht with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inr (Or.inl ⟨_, (label_prism ht).2⟩)
    · exact Or.inr (Or.inl ⟨t, ht⟩)
    · exact Or.inl ⟨t, ht⟩
  · exact Or.inr (Or.inr ⟨t, ht⟩)
  · exact Or.inr (Or.inr ⟨_, (label_prism ht).2⟩)

/-- Exchanging two copies of a manifold with a point is not related to the cylinder on them. -/
theorem not_collarEquiv_renumber_swap {M : DefectObj D} {v : ℕ} (hv : v ∈ M.complex.vertices) :
    ¬ (renumber (M.tensor M) (M.tensor M) swapRename).CollarEquiv (cylinder (M.tensor M)) := by
  intro h
  set X := M.tensor M with hXdef
  have hX := hasEnds_cylinder X
  have hi : Set.InjOn swapRename X.complex.vertices := injective_swapRename.injOn
  have hc : X.complex = X.complex.map swapRename := DefectObj.complex_swap M M
  -- both sides are, relative to the ends, the plain cylinder
  have hsimp : (cylinder X).collared.IsoRelEnds (cylinder X) :=
    (IsoRelEnds.comp (hX.comp hX) hX hX hX (isoRelEnds_cylinder_comp_cylinder X) (.refl hX)).trans
      (isoRelEnds_cylinder_comp_cylinder X)
  have h' : ((cylinder X).twistOut X swapRename).IsoRelEnds (cylinder X) :=
    (IsoRelEnds.twistOut hsimp hi hc).symm.trans
      (((isoRelEnds_collared_twistOut hX hi hc).symm.trans
        (renumber_eq_twistOut X X swapRename ▸ h)).trans hsimp)
  obtain ⟨e, hei, heo⟩ := h'
  let A : Set ℕ := {p | p / 3 % 2 = 0}
  have hA : ∀ t ∈ (cylinder X).complex.faces, (∀ p ∈ t, p ∈ A) ∨ ∀ p ∈ t, p ∉ A := fun t ht => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ht)
    have hf : t.image (· / 3) ∈ X.complex.faces := by
      rw [mem_faces, (label_prism (M := X.complex) hx).2]; rfl
    rw [hXdef, DefectObj.tensor, faces_union] at hf
    rcases hf with hf | hf <;> obtain ⟨r, -, hr⟩ := exists_of_mem_faces_map hf
    · refine Or.inl fun p hp => ?_
      obtain ⟨a, -, ha⟩ := mem_image.1 (hr.symm ▸ mem_image_of_mem (· / 3) hp)
      show p / 3 % 2 = 0
      omega
    · refine Or.inr fun p hp => ?_
      obtain ⟨a, -, ha⟩ := mem_image.1 (hr.symm ▸ mem_image_of_mem (· / 3) hp)
      show ¬ p / 3 % 2 = 0
      omega
  have hu : 2 * v ∈ X.complex.vertices :=
    vertices_union.ge (Or.inl ((vertices_map (injOn_two_mul _)).ge ⟨v, hv, rfl⟩))
  have hw : 2 * v + 1 ∈ X.complex.vertices :=
    vertices_union.ge (Or.inr ((vertices_map (injOn_two_mul_add_one _)).ge ⟨v, hv, rfl⟩))
  have hedge : ∀ a b, a / 3 = 2 * v → b / 3 = 2 * v → a % 3 + 1 = b % 3 →
      ({a, b} : Finset ℕ) ∈ ((cylinder X).twistOut X swapRename).complex.faces := by
    intro a b ha hb hab
    change (prismLabel X.complex {a, b}).isSome
    have h2 : (({a, b} : Finset ℕ).image (· / 3)) = {2 * v} := by simp [image_insert, ha, hb]
    rw [prismLabel, if_pos ⟨fun p hp q hq => by
        simp only [mem_insert, mem_singleton] at hp hq; omega, fun p hp q hq _ => by
        simp only [mem_insert, mem_singleton] at hp hq; omega⟩, h2]
    exact hu
  have e₁ := e.mem_iff_of_edge hA (u := 3 * (2 * v)) (v := 3 * (2 * v) + 1) (by omega)
    (hedge _ _ (by omega) (by omega) (by omega))
  have e₂ := e.mem_iff_of_edge hA (u := 3 * (2 * v) + 1) (v := 3 * (2 * v) + 2) (by omega)
    (hedge _ _ (by omega) (by omega) (by omega))
  have hend := e₁.trans e₂
  -- the incoming end of the first copy stays, the outgoing one is that of the second
  obtain ⟨x, hx, hex⟩ := hei {2 * v} hu (Pi.single (2 * v) 1)
    (fun q => by by_cases hq : q = 2 * v <;> simp [hq]) (by simp)
  obtain ⟨y, hy, hey⟩ := heo {2 * v + 1} hw (Pi.single (2 * v + 1) 1)
    (fun q => by by_cases hq : q = 2 * v + 1 <;> simp [hq]) (by simp)
  have hmark : ∀ (f : ℕ → ℕ) (a : ℕ), markPoint f {a} (Pi.single a 1) = Pi.single (f a) 1 :=
    fun f a => funext fun q => by
      by_cases hq : f a = q
      · subst hq; simp [markPoint, filter_singleton]
      · simp [markPoint, filter_singleton, hq, Ne.symm hq]
  have hinv : Function.invFunOn swapRename X.complex.vertices (2 * v + 1) = 2 * v := by
    conv_lhs => rw [← swapRename_two_mul v]
    exact hi.leftInvOn_invFunOn hu
  rw [hmark] at hx hex hy hey
  have hxe : x = ⟨_, single_mem_points (P := (cylinder X).complex)
      (mem_vertices_prism.2 (show 3 * (2 * v) / 3 ∈ X.complex.vertices by
        rwa [show 3 * (2 * v) / 3 = 2 * v by omega]))⟩ := Subtype.ext hx
  have hye : y = ⟨_, single_mem_points (P := (cylinder X).complex)
      (mem_vertices_prism.2 (show (3 * (2 * v) + 2) / 3 ∈ X.complex.vertices by
        rwa [show (3 * (2 * v) + 2) / 3 = 2 * v by omega]))⟩ := Subtype.ext (by
    rw [hy]; simp [twistOut, cylinder, hinv])
  subst hxe hye
  have hsupp : ∀ q, q ∈ (prism X.complex).vertices →
      (prism X.complex).support (Pi.single q 1) = {q} := fun q hq => by
    ext p
    by_cases hp : p = q
    · subst hp
      simp [StratifiedComplex.support, mem_vertexFinset, hq]
    · simp [StratifiedComplex.support, hp]
  simp only [twistOut, cylinder, inMap_mk, outMap_mk, complex_mk] at hex hey hend
  rw [hex, hey, hsupp _ (mem_vertices_prism.2 (by rwa [show 3 * (2 * v) / 3 = 2 * v by omega])),
    hsupp _ (mem_vertices_prism.2
      (by rwa [show (3 * (2 * v + 1) + 2) / 3 = 2 * v + 1 by omega]))] at hend
  have : (3 * (2 * v + 1) + 2) / 3 % 2 = 0 :=
    hend.1 (fun p hp => by rw [mem_singleton.1 hp]; show 3 * (2 * v) / 3 % 2 = 0; omega) _
      (mem_singleton_self _)
  omega

end Prebordism

end DefectTQFT

end
