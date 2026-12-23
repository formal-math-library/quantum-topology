/-
From the replacement of straight strands by a braid in a ball to the insertion of a braid, after
Habiro, Claspers and finite type invariants of links, §5.3.
-/
import Canon.Bridge.Proofs.Clasper.BraidBallRelink
import Canon.Bridge.Proofs.Clasper.BraidBallStrand
import Canon.Bridge.Proofs.Clasper.LinkIsotopy
import Canon.Lemmas.Braid.Perm
import Canon.Lemmas.Braid.Representative
import Canon.Lemmas.Clasper.PureBraidRelated

/-!
# A replacement in a ball is an insertion

If two links with arcs are related by a replacement of straight strands in a ball by a braid of a
term of the lower central series, then they are related by the insertion of that braid: the ball,
moved by one along the line of the end points, contains the cylinder, and the sliding strands are
deformed into the turning ones.

## Main results

* `Clasper.Link.PEquivalentUpToIsotopy.of_isPkPrimeEquivalent`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

open Canon.BraidWord (SeesBraidIn IsStrands box)

namespace BraidBall

/-- The unit vector along the line of the end points of the braids. -/
def shift : (EuclideanSpace ℝ (Fin 3)) := !₂[1, 0, 0]

/-- Moved by one, the standard box lies in the box of `Canon.BraidWord`. -/
theorem image_shift_braidBox_subset (n : ℕ) :
    (fun x : (EuclideanSpace ℝ (Fin 3)) => x + shift) '' Braid.braidBox n ⊆ box n := by
  rintro _ ⟨p, ⟨h0, h0', h1, h1', h2, h2'⟩, rfl⟩
  simp [box, shift]
  exact ⟨⟨by linarith, by linarith⟩, ⟨h1, h1'⟩, h2, h2'⟩

/-- Moved by one, the points of paths in the plane make up the strands one to their right. -/
theorem image_shift_paths {n : ℕ} {f : Fin n → ℝ → ℂ} {G : Fin n → ℝ → (EuclideanSpace ℝ (Fin 3))}
    (hG : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1, G k z = !₂[(f k (1 - z)).re + 1, (f k (1 - z)).im, z]) :
    (fun x : (EuclideanSpace ℝ (Fin 3)) => x + shift) '' {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
      p = !₂[(f k s).re, (f k s).im, 1 - s]} = ⋃ k, G k '' Icc 0 1 := by
  have key : ∀ k s, s ∈ Icc (0 : ℝ) 1 →
      (!₂[(f k s).re, (f k s).im, 1 - s] : (EuclideanSpace ℝ (Fin 3))) + shift = G k (1 - s) := fun
          k s hs => by
    rw [hG k (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    ext j
    fin_cases j <;> simp [shift]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨k, s, h0, h1, rfl⟩, rfl⟩
    exact mem_iUnion.2 ⟨k, 1 - s, ⟨by linarith, by linarith⟩, (key k s ⟨h0, h1⟩).symm⟩
  · intro x hx
    obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
    refine ⟨_, ⟨k, 1 - z, by linarith [hz.2], by linarith [hz.1], rfl⟩, ?_⟩
    show (!₂[(f k (1 - z)).re, (f k (1 - z)).im, 1 - (1 - z)] : (EuclideanSpace ℝ (Fin 3))) + shift
        = _
    rw [key k (1 - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩, sub_sub_cancel]

end BraidBall

namespace Link

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
  {a c : ℕ} {P : Fin a × Bool → M}

/-- A link of `Canon.ProperLink` isotopic to a converted link has the ends of the pattern. -/
theorem arc_fromEnd_of_isIsotopic {γ : Link J M P c} {L : Canon.ProperLink J M c a}
    (h : γ.toProperLink.IsIsotopic L) (i : Fin a) (b : Bool) :
    L.arc i (fromEnd b 0) = P (i, b) := by
  obtain ⟨Φ, Ψ, -, -, -, hend, -, h01⟩ := Canon.ProperLink.isIsotopic_iff_isotopyStep.1 h
  cases b
  · simp only [fromEnd, Bool.false_eq_true, if_false]
    rw [← (h01 i 0 (by simp)).2, (hend i 1).1]
    simp [γ.arc_zero]
  · simp only [fromEnd, if_true, sub_zero]
    rw [← (h01 i 1 (by simp)).2, (hend i 1).2]
    simp [γ.arc_one]

open BraidBall in
/-- Links whose converted links are related by a replacement of straight strands in a ball by a
braid of the `k`-th term of the lower central series are related by the insertion of such a
braid. -/
theorem PEquivalentUpToIsotopy.of_isPkPrimeEquivalent {o : Manifold.Orientation J M} {k : ℕ}
    {γ γ' : Link J M P c}
    (h : γ.toProperLink.IsPkPrimeEquivalent o.toOther k γ'.toProperLink) :
    γ.PEquivalentUpToIsotopy k γ' := by
  obtain ⟨g, g', h₁, h₂, n, w, hw, hmem, hr⟩ := h
  have hperm : Canon.BraidGroup.toPerm (Canon.BraidGroup.ofWord w) = 1 := MonoidHom.mem_ker.1 hw
  obtain ⟨e, hpos, hL, hrel⟩ := Canon.BraidWord.exists_straight_box hperm hr
  have hS : IsStrands (Canon.BraidWord.strand w) :=
    Canon.BraidWord.isStrands_strand_of_toPerm hperm
  have h₁' : γ'.toProperLink.IsIsotopic (hL.relinkLink hS) :=
    .trans _ _ _ (.symm _ _ h₂) (.symm _ _ (hrel hS))
  set γ₀ := γ.ofProperLink g fun i b => arc_fromEnd_of_isIsotopic h₁ i b with hγ₀
  set γ₀' := γ'.ofProperLink (hL.relinkLink hS) fun i b => arc_fromEnd_of_isIsotopic h₁' i b
    with hγ₀'
  -- the braid of the word
  have hb : Braid.BraidGroup.mk n (FreeGroup.mk w) ∈ Braid.PureBraidGroup n := by
    rw [Braid.PureBraidGroup, MonoidHom.mem_ker, ← Braid.toPerm_groupEquiv, Braid.groupEquiv_mk,
        hperm]
  have hsp : Braid.strandPerm w = 1 := by
    rw [Braid.strandPerm_eq_toPerm_inv, MonoidHom.mem_ker.1 hb, inv_one]
  refine IsRelatedByBraid.pEquivalentUpToIsotopy (o := o) (b := ⟨_, hb⟩)
    ((mem_lowerCentralSeries_iff (x := ⟨_, hw⟩) (Braid.groupEquiv_mk w)).2 hmem)
    ⟨γ₀, γ₀', ?_, ?_, ?_⟩
  · exact equivalent_iff_isIsotopic.2
      (.trans _ _ _ h₁ (.symm _ _ (isIsotopic_toProperLink_ofProperLink γ g _)))
  · exact equivalent_iff_isIsotopic.2
      (.trans _ _ _ h₁' (.symm _ _ (isIsotopic_toProperLink_ofProperLink γ' _ _)))
  -- the cylinder
  set i : (EuclideanSpace ℝ (Fin 3)) → M := e ∘ fun x => x + shift with hi
  set Γ : ℝ → Fin n → ℝ → ℂ := fun v k s => blend w (1 - v) k ((w.length : ℝ) * s) with hΓ
  set β : Set (EuclideanSpace ℝ (Fin 3)) := {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
    p = !₂[(Γ 1 k s).re, (Γ 1 k s).im, 1 - s]} with hβdef
  have hΓ0 : ∀ k s, Γ 0 k s = Braid.strand w k ((w.length : ℝ) * s) := fun k s => by
    simp only [hΓ, sub_zero, blend_one]
  have hβ : Braid.IsGeometricBraidOf (Braid.BraidGroup.mk n (FreeGroup.mk w)) β := by
    refine ⟨w, Γ, rfl, fun k => ?_, fun v _ k => ⟨?_, ?_⟩, fun v hv s _ => ?_,
      fun v hv s _ k => ?_, ?_, rfl⟩
    · exact (contDiff_blend w k).comp
        ((contDiff_const.sub contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
    · simp only [hΓ, mul_zero]
      exact blend_of_outside hsp _ k (Or.inl le_rfl)
    · simp only [hΓ, mul_one]
      rw [blend_of_outside hsp _ k (Or.inr le_rfl), blend_of_outside hsp _ k (Or.inr le_rfl)]
    · exact blend_injective w ⟨by linarith [hv.2], by linarith [hv.1]⟩ _
    · exact blend_mem w ⟨by linarith [hv.2], by linarith [hv.1]⟩ k _
    · simp only [hΓ0]
      rfl
  have hnil : Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) ⊆ Braid.braidBox n :=
    (Braid.isGeometricBraidOf_geometricBraid _).subset_braidBox
  have himgNil : i '' Braid.geometricBraid ([] : List (Fin (n - 1) × Bool)) =
      e '' Canon.BraidWord.geometricBraid ([] : Canon.BraidWord n) := by
    rw [Braid.geometricBraid_nil, hi, image_comp]
    have := image_shift_paths (n := n) (f := fun k _ => (k.val : ℂ))
      (G := Canon.BraidWord.strand ([] : Canon.BraidWord n))
      fun k z _ => by simp [Canon.BraidWord.strand_nil]
    simp only [Complex.natCast_re, Complex.natCast_im] at this
    rw [this]
    rfl
  have himgβ : i '' β = e '' Canon.BraidWord.geometricBraid w := by
    rw [hi, image_comp, hβdef, image_shift_paths (f := Γ 1)
      (G := Canon.BraidWord.strand w) fun k z _ => ?_]
    · rfl
    · simp [hΓ, blend, Canon.BraidWord.strand]
  have hsubE : i '' Braid.braidBox n ⊆ e '' box n := by
    rw [hi, image_comp]
    exact image_mono (image_shift_braidBox_subset n)
  have hinter : ∀ {X : Set M} {S : Set (EuclideanSpace ℝ (Fin 3))}, S ⊆ Braid.braidBox n →
      X ∩ e '' box n = i '' S → X ∩ i '' Braid.braidBox n = i '' S := fun {X S} hS hX => by
    rw [← inter_eq_right.2 hsubE, ← inter_assoc, hX, inter_eq_left.2 (image_mono hS)]
  have hkey : ∀ x ∈ g.image, x ∉ i '' Braid.braidBox n ∨ Canon.BraidWord.relink e
      (Canon.BraidWord.strand ([] : Canon.BraidWord n)) (Canon.BraidWord.strand w) x ∉
        i '' Braid.braidBox n → Canon.BraidWord.relink e
          (Canon.BraidWord.strand ([] : Canon.BraidWord n)) (Canon.BraidWord.strand w) x = x := by
    intro x hx hor
    rcases hL.inside_or_outside hx with ⟨p, z, hz, rfl⟩ | hb'
    · exfalso
      rw [hL.relink_strand _ p hz] at hor
      rcases hor with h' | h'
      · exact h' (image_mono hnil (himgNil.symm.subset
          (mem_image_of_mem e (mem_iUnion.2 ⟨p, z, hz, rfl⟩))))
      · exact h' (image_mono hβ.subset_braidBox (himgβ.symm.subset
          (mem_image_of_mem e (mem_iUnion.2 ⟨p, z, hz, rfl⟩))))
    · exact SeesBraidIn.relink_of_notMem _ hb'
  refine ⟨β, i, hβ, hpos.2.1.comp (contDiff_id.add contDiff_const).contMDiff, ?_, ?_, ?_, ?_,
    fun j => ⟨Diffeomorph.refl _ _ _, rfl, fun t ht => ?_⟩,
    fun j => ⟨Diffeomorph.refl _ _ _, fun s => rfl, fun s hs => ?_⟩⟩
  · refine ((Manifold.Orientation.euclidean 3).preserves_toOther_iff o i).1 ?_
    rw [Manifold.Orientation.toOther_euclidean]
    refine hpos.isOrientationPreserving.comp ?_ (hpos.2.1.mdifferentiable (by simp))
      ((contDiff_id.add contDiff_const).contMDiff.mdifferentiable
        (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    rw [← Manifold.Orientation.toOther_euclidean]
    exact ((Manifold.Orientation.euclidean 3).preserves_toOther_iff _ _).2
      (preserves_euclidean_add_const shift)
  · exact (hpos.1.injective.comp (add_left_injective shift)).injOn
  · rw [hγ₀, carrier_ofProperLink]
    exact hinter hnil (hL.inter_box.trans himgNil.symm)
  · rw [hγ₀', carrier_ofProperLink]
    exact hinter hβ.subset_braidBox
      (((image_relinkLink_inter hL hS).trans rfl).trans himgβ.symm)
  · exact hkey _ (Canon.BraidWord.arc_mem_image g j t.2) ht
  · exact hkey _ (Canon.BraidWord.circle_mem_image g j _) hs

end Link

end Clasper
