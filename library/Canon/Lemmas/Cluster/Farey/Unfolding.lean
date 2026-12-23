/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Farey.Development
import Canon.Lemmas.FareySet.Development.Lift

/-!
# Words for the cusps of a lifted triangulation

A lifted triangulation is isomorphic to the unfolding of the table of the sides of its faces, so
each of its cusps is the end of a dart reached by a word, with integer coordinates in the frame of
the first dart.  Cusps are equal exactly when the determinant of these coordinates vanishes, and
three cusps are counterclockwise exactly when the product of their determinants is negative.

## Main results

* `Cluster.Farey.Chart.exists_cuspWord`: words for the cusps, with the corners and the deck
  transformations read on the words.
-/

open scoped MatrixGroups

namespace Cluster.Farey

open FareySet FareySet.Modular FareySet.Development FareySet.IdealTriangulation

/-- The product of the determinants of three vectors of the plane, in cyclic order. -/
def orientation (a b c : ℤ × ℤ) : ℤ :=
  det₂ a b * det₂ b c * det₂ c a

/-- The cusp of the modular curves with the mirrored coordinates. -/
def mirrorCusp (u : ℤ × ℤ) : Cusp :=
  ofVec (u.1, -u.2)

/-- A word sends a nonzero vector to a nonzero vector. -/
theorem actInt_ne_zero (w : List Move) {u : ℤ × ℤ} (hu : u ≠ 0) : actInt w u ≠ 0 := by
  intro h
  have h1 := det₂_actInt w u (1, 0)
  have h2 := det₂_actInt w u (0, 1)
  simp only [h, det₂, Prod.fst_zero, Prod.snd_zero] at h1 h2
  exact hu (Prod.ext (by simpa using h2.symm) (by simpa using h1.symm))

/-- Mirrored coordinates give the same cusp exactly when their determinant vanishes. -/
theorem mirrorCusp_eq_iff {u v : ℤ × ℤ} (hu : u ≠ 0) (hv : v ≠ 0) :
    mirrorCusp u = mirrorCusp v ↔ det₂ u v = 0 := by
  rw [mirrorCusp, mirrorCusp, ofVec_eq_ofVec_iff (by simpa [Prod.ext_iff] using hu)
    (by simpa [Prod.ext_iff] using hv)]
  simp only [Modular.det, det₂]
  constructor <;> intro h <;> linarith

/-- Mirrored coordinates reverse the orientation. -/
theorem sbtw_mirrorCusp_iff {a b c : ℤ × ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    sbtw (mirrorCusp a) (mirrorCusp b) (mirrorCusp c) ↔ orientation a b c < 0 := by
  rw [mirrorCusp, mirrorCusp, mirrorCusp, sbtw_ofVec_iff (by simpa [Prod.ext_iff] using ha)
    (by simpa [Prod.ext_iff] using hb) (by simpa [Prod.ext_iff] using hc)]
  simp only [Modular.det, orientation, det₂]
  constructor <;> intro h <;> linarith

/-- The word `w` has the matrix `g`, in mirrored coordinates and up to sign. -/
def HasMatrix (w : List Move) (g : SL(2, ℤ)) : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ u : ℤ × ℤ,
    actInt w u = (ε * (g 0 0 * u.1 - g 0 1 * u.2), ε * (-(g 1 0 * u.1) + g 1 1 * u.2))

/-- A word with a matrix acts on cusps as the matrix. -/
theorem HasMatrix.mirrorCusp_actInt {w : List Move} {g : SL(2, ℤ)} (h : HasMatrix w g)
    {u : ℤ × ℤ} (hu : u ≠ 0) : mirrorCusp (actInt w u) = g • mirrorCusp u := by
  obtain ⟨ε, hε, h⟩ := h
  rw [mirrorCusp, mirrorCusp, smul_ofVec g (by simpa [Prod.ext_iff] using hu)]
  have hne : actInt w u ≠ 0 := actInt_ne_zero w hu
  have hu' : (u.1, -u.2) ≠ (0 : ℤ × ℤ) := by simpa [Prod.ext_iff] using hu
  rw [ofVec_eq_ofVec_iff (by simpa [Prod.ext_iff] using hne) ?_]
  · rw [h u]
    simp only [Modular.det, Modular.act]
    ring
  · intro h0
    have hg := det_apply g
    have e1 := congrArg Prod.fst h0
    have e2 := congrArg Prod.snd h0
    simp only [Modular.act, Prod.fst_zero, Prod.snd_zero] at e1 e2
    apply hu'
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero]
    · linear_combination g 1 1 * e1 - g 0 1 * e2 - u.1 * hg
    · linear_combination -g 1 0 * e1 + g 0 0 * e2 + u.2 * hg

namespace Chart

variable {F ι L : Type*} [Field L] (H : Chart (F × Fin 3) L) {side : F → Fin 3 → ι}
  {a₀ : F × Fin 3}

/-- Every walk through the table is read by a word. -/
theorem exists_hasMatrix_of_walk (hrot : ∀ a, H.rot a = next a)
    (hglue : ∀ a b, Glued side a b → H.glue a = b) {b : F × Fin 3} {g : SL(2, ℤ)}
    (h : Walk side a₀ b g) : ∃ w, H.dest a₀ w = b ∧ HasMatrix w g := by
  induction h with
  | refl => exact ⟨[], rfl, 1, Or.inl rfl, fun u => by simp [actInt]⟩
  | @rot b m _ ih =>
    obtain ⟨w, hw, ε, hε, h⟩ := ih
    refine ⟨w ++ [.rot], by rw [dest_append, hw]; simp [dest, hrot], ε, hε, fun u => ?_⟩
    rw [actInt_append, h]
    simp only [actInt, mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero,
      mul_apply_one_one, turn_apply_zero_zero, turn_apply_zero_one, turn_apply_one_zero,
      turn_apply_one_one]
    ext <;> simp only <;> ring
  | @flip b c m _ hbc ih =>
    obtain ⟨w, hw, ε, hε, h⟩ := ih
    refine ⟨w ++ [.glue], by rw [dest_append, hw]; simp [dest, hglue _ _ hbc], -ε,
      by omega, fun u => ?_⟩
    rw [actInt_append, h]
    simp only [actInt, mul_apply_zero_zero, mul_apply_zero_one, mul_apply_one_zero,
      mul_apply_one_one]
    simp [cross, Modular.mk]
    constructor <;> ring

end Chart

namespace Chart

variable {L : Type*} [Field L] {n : ℕ} {ι : Type*} {side : Fin n → Fin 3 → ι}
  (H : Chart (Fin n × Fin 3) L) {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [IsFareyAction G C] {label : Sym2 C → Option ι} {π : C × C × C → Fin n × Fin 3}

/-- **Words for the cusps of a lifted triangulation.**  With words read from the dart `a₀`: two
cusps are equal exactly when their coordinates are dependent, three are counterclockwise exactly
when their orientation is negative, every corner is reached by a word that ends over it with its
three cusps in the places of the start, the end and the next end, and every deck transformation is
a word that returns to `a₀`. -/
theorem exists_cuspWord (hrot : ∀ a, H.rot a = next a)
    (hglue : ∀ a b, Glued side a b → H.glue a = b) (hs : Surface.SideLeTwo side)
    (hconn : ∀ f g, Relation.ReflTransGen (Surface.FaceLinked side) f g)
    (hT : IsLabelling G label) (hπ : IsCornerMap G label side π) (a₀ : Fin n × Fin 3) :
    ∃ word : C → List Move,
      (∀ c c', det₂ (actInt (word c) (0, 1)) (actInt (word c') (0, 1)) = 0 ↔ c = c') ∧
      (∀ a b c, sbtw a b c ↔
        orientation (actInt (word a) (0, 1)) (actInt (word b) (0, 1))
          (actInt (word c) (0, 1)) < 0) ∧
      (∀ v x y, IsCorner label v x y → ∃ w, H.dest a₀ w = π (v, x, y) ∧
        det₂ (actInt w (1, 0)) (actInt (word v) (0, 1)) = 0 ∧
        det₂ (actInt w (0, 1)) (actInt (word x) (0, 1)) = 0 ∧
        det₂ (actInt w (-1, 1)) (actInt (word y) (0, 1)) = 0) ∧
      ∀ g : G, ∃ γ, H.dest a₀ γ = a₀ ∧ ∀ c,
        det₂ (actInt (γ ++ word c) (0, 1)) (actInt (word (g • c)) (0, 1)) = 0 := by
  classical
  have := Development.isFareyAction (a₀ := a₀) hs
  obtain ⟨φ, f, hfg, hfs, -, hfc⟩ := exists_equiv_of_isCornerMap hT
    (Development.isLabelling (a₀ := a₀) hs) hπ
    (Development.isCornerMap hs (exists_walk_of_faceLinked (hconn a₀.1)))
  have h10 : ((1, 0) : ℤ × ℤ) ≠ 0 := by simp
  have h01 : ((0, 1) : ℤ × ℤ) ≠ 0 := by simp
  have h11 : ((-1, 1) : ℤ × ℤ) ≠ 0 := by simp
  have c10 : mirrorCusp (1, 0) = infty := by simp [mirrorCusp, ofVec_of_eq_zero]
  have c01 : mirrorCusp (0, 1) = ofRat 0 := by
    rw [ofRat_zero_eq_ofVec, mirrorCusp, ofVec_eq_ofVec_iff (by simp) (by simp)]
    simp [Modular.det]
  have c11 : mirrorCusp (-1, 1) = ofRat 1 := by
    rw [ofRat_one_eq_ofVec, mirrorCusp, ofVec_eq_ofVec_iff (by simp) (by simp)]
    simp [Modular.det]
  have hword : ∀ c : C, ∃ w, mirrorCusp (actInt w (0, 1)) = (f c).1 := by
    intro c
    obtain ⟨b, g, hg, hgc⟩ := (f c).2
    obtain ⟨w, -, hw⟩ := H.exists_hasMatrix_of_walk hrot hglue hg
    refine ⟨w ++ [.rot, .rot], ?_⟩
    rw [actInt_append, ← hgc, ← c10, ← hw.mirrorCusp_actInt h10,
      mirrorCusp_eq_iff (actInt_ne_zero _ (actInt_ne_zero _ h01)) (actInt_ne_zero _ h10),
      det₂_actInt]
    simp [actInt, det₂]
  choose word hword using hword
  have hne : ∀ c, actInt (word c) (0, 1) ≠ 0 := fun c => actInt_ne_zero _ h01
  refine ⟨word, fun c c' => ?_, fun a b c => ?_, fun v x y h => ?_, fun g => ?_⟩
  · rw [← mirrorCusp_eq_iff (hne c) (hne c'), hword, hword]
    exact ⟨fun h => f.injective (Subtype.ext h), fun h => by rw [h]⟩
  · rw [← hfs, sbtw_iff_coe, ← hword, ← hword, ← hword,
      sbtw_mirrorCusp_iff (hne a) (hne b) (hne c)]
  · obtain ⟨hc, hπ'⟩ := hfc v x y h
    obtain ⟨b, hb⟩ := (Development.isCorner_iff hs).1 hc
    obtain ⟨g, hg, g1, g2, g3⟩ := id hb
    obtain ⟨w, hw, hM⟩ := H.exists_hasMatrix_of_walk hrot hglue hg
    refine ⟨w, by rw [hw, ← hπ', cornerMap_eq hs hb], ?_, ?_, ?_⟩
    · rw [← mirrorCusp_eq_iff (actInt_ne_zero _ h10) (hne v), hword, hM.mirrorCusp_actInt h10,
        c10, g1]
    · rw [← mirrorCusp_eq_iff (actInt_ne_zero _ h01) (hne x), hword, hM.mirrorCusp_actInt h01,
        c01, g2]
    · rw [← mirrorCusp_eq_iff (actInt_ne_zero _ h11) (hne y), hword, hM.mirrorCusp_actInt h11,
        c11, g3]
  · obtain ⟨m, hm, hgm⟩ := exists_walk_of_deck (φ g)
    obtain ⟨γ, hγ, hM⟩ := H.exists_hasMatrix_of_walk hrot hglue hm
    refine ⟨γ, hγ, fun c => ?_⟩
    rw [actInt_append, ← mirrorCusp_eq_iff (actInt_ne_zero _ (hne c)) (hne _), hword,
      hM.mirrorCusp_actInt (hne c), hword, hfg, hgm]

end Chart

end Cluster.Farey
