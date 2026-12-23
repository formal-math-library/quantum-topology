/-
Curves of a sphere with four punctures are joined by curves that meet twice.
-/
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.Birman
import Canon.Lemmas.Checks.Surface.Proofs.SphereFour.ConcentricCircles
import Canon.FurtherTheorems.CurveGraphDiameter.Proofs.SphereFour

/-!
# Joining the curves of the four-punctured sphere

The half turn about two marked points and the quarter turn `z ↦ (z + 1) / (1 - z)` generate the
mapping class group.  The circle round the two points is kept by the half turn and meets its image
under the quarter turn in two points.  As the classes form one orbit, curves that meet twice join
all of them (an argument of Putman).

## Main results

* `FurtherTheorems.CurveGraphDiameter.rel_map_off`: the argument.
* `FurtherTheorems.CurveGraphDiameter.joinsClasses_sphereFour`
-/

open Function Set Surface Topology
open Export.SphereFour
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {o : Manifold.Orientation (𝓡 2) M} {P : Set M}

/-- An invariant equivalence relation relates a curve class to all its images if it relates it to
the images under generators of the mapping class group. -/
theorem rel_map_off {r : EssentialCurveClass ↥Pᶜ → EssentialCurveClass ↥Pᶜ → Prop}
    (hr : Equivalence r) (hinv : ∀ (f : diffeoGroup o P) {a b}, r a b →
      r (EssentialCurveClass.map (off o P f) a) (EssentialCurveClass.map (off o P f) b))
    {T : Set (diffeoGroup o P)}
    (hT : Subgroup.closure ((fun f => (QuotientGroup.mk f : Mod o P)) '' T) = ⊤)
    {c : EssentialCurveClass ↥Pᶜ} (hc : ∀ f ∈ T, r c (EssentialCurveClass.map (off o P f) c))
    (f : diffeoGroup o P) : r c (EssentialCurveClass.map (off o P f) c) := by
  let K : Subgroup (diffeoGroup o P) :=
    { carrier := {f | r c (EssentialCurveClass.map (off o P f) c)}
      mul_mem' := fun {f g} hf hg => by
        show r c _
        rw [map_mul, EssentialCurveClass.map_mul]
        exact hr.trans hf (hinv f hg)
      one_mem' := by
        show r c _
        rw [map_one, EssentialCurveClass.map_one]
        exact hr.refl c
      inv_mem' := fun {f} hf => by
        have h := hinv f⁻¹ hf
        rw [← EssentialCurveClass.map_mul, ← map_mul, inv_mul_cancel, map_one,
          EssentialCurveClass.map_one] at h
        exact hr.symm h }
  have hK : (⊤ : Subgroup (Mod o P)) ≤ K.map (QuotientGroup.mk' _) := by
    rw [← hT, Subgroup.closure_le]
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨f, hc f hf, rfl⟩
  obtain ⟨k, hk, hkf⟩ := hK (Subgroup.mem_top (QuotientGroup.mk f : Mod o P))
  rw [← map_off_eq hkf]
  exact hk

/-- The invariant circle and its image under the quarter turn meet at most in `i` and `-i`. -/
theorem eq_I_or_eq_neg_I {z w : ℂ} (hz : z ∈ invariantCircle) (hw : w ∈ invariantCircle)
    (h : w * (1 - z) = z + 1) : w = Complex.I ∨ w = -Complex.I := by
  rw [mem_invariantCircle, Complex.normSq_apply] at hz hw
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, zero_sub, add_zero] at h1 h2
  have hx : z.re = 0 := by
    linear_combination (1 / 5) * (((1 - z.re) ^ 2 + z.im ^ 2) * hw + hz -
      (w.re * (1 - z.re) + w.im * z.im - (z.re + 1) + z.re + 3) * h1 -
      (w.im * (1 - z.re) - w.re * z.im - z.im + z.im) * h2)
  rw [hx] at hz h1 h2
  have hu : w.re = 0 := by linear_combination (1 / 2) * (h1 - z.im * h2 - (w.re + 1) * hz)
  have hv : w.im * w.im = 1 := by rw [hu] at hw; linarith
  exact (mul_self_eq_one_iff.1 hv).imp (fun h => Complex.ext (by simp [hu]) (by simp [h]))
    fun h => Complex.ext (by simp [hu]) (by simp [h])

/-- The classes of the half turn and the quarter turn generate. -/
theorem closure_eq_top {P : Finset M} {S ρ : diffeoGroup o (P : Set M)}
    {Φ : Surface.SphereFour.Mod ≃* Mod o (P : Set M)}
    (hΦ : ∀ i : Fin 3, Φ (Surface.SphereFour.halfTwist i) =
      QuotientGroup.mk (ρ ^ (i : ℕ) * S * (ρ ^ (i : ℕ))⁻¹)) :
    Subgroup.closure ((fun f => (QuotientGroup.mk f : Mod o (P : Set M))) '' {S, ρ}) = ⊤ := by
  set L := Subgroup.closure ((fun f => (QuotientGroup.mk f : Mod o (P : Set M))) '' {S, ρ})
  have hmem : ∀ f ∈ ({S, ρ} : Set (diffeoGroup o (P : Set M))), QuotientGroup.mk f ∈ L :=
    fun f hf => Subgroup.subset_closure (mem_image_of_mem _ hf)
  have h : (⊤ : Subgroup Surface.SphereFour.Mod) ≤ L.comap Φ.toMonoidHom := by
    rw [← Surface.SphereFour.Sanity.closure_range_halfTwist, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    show Φ _ ∈ L
    rw [hΦ]
    have hi := Subgroup.pow_mem _ (hmem ρ (.inr rfl)) i
    exact mul_mem (mul_mem hi (hmem S (.inl rfl))) (inv_mem hi)
  refine (Subgroup.eq_top_iff' _).2 fun y => ?_
  obtain ⟨x, rfl⟩ := Φ.surjective y
  exact h (Subgroup.mem_top x)

/-- Curves that meet twice join all curve classes of a sphere with four punctures. -/
theorem joinsClasses_sphereFour [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 2) M)
    (hM : IsOfType M 0 0 0) {P : Finset M} (hP : P.card = 4)
    (hs : HasSlopes ↥(P : Set M)ᶜ 2) : JoinsClasses ↥(P : Set M)ᶜ 2 := by
  obtain ⟨Φ, ψ, S, ρ, hψ, -, hS, hρ, hΦ⟩ := Checks.SphereFour.exists_mulEquiv_mod o hM hP
  -- the circle round the first two marked points, and the isotopic invariant circle
  have hsys := isEssentialCurveSystem_image_circle hψ
  have hC : ψ '' circleSet ⊆ (P : Set M)ᶜ := hsys.subset.trans fun x hx => hx.2
  have hess : IsEssentialCurve (Subtype.val ⁻¹' (ψ '' circleSet) : Set ↥(P : Set M)ᶜ) := by
    refine (isEssentialCurve_preimage_iff P.finite_toSet ?_ hC).2 hsys
    have h := (essential_circleSet.1.image IsEmbedding.subtypeVal).image
      hψ.isOpenEmbedding.isEmbedding
    rwa [EssentialCurve.image_val_preimage circleSet_subset] at h
  let c := EssentialCurveClass.mk _ hess
  have hSc : EssentialCurveClass.map (off o P S) c = c := by
    refine EssentialCurveClass.eq_of_mem (EssentialCurveClass.mem_map ⟨hess, rfl⟩) ?_
    rw [off_image_preimage S hC hC]
    · exact ⟨hess, rfl⟩
    · rw [image_image]
      simp only [hS]
      rw [← image_image ψ, turn_false_image_circleSet]
  obtain ⟨D, hD1, hD⟩ := Checks.SphereFour.exists_image_circleSet_eq o.toOther hψ
  let D' := (diffeoGroupEquivOther o (P : Set M)).symm D
  have hDc : EssentialCurveClass.map (off o P D') c = c := by
    rw [map_off_eq (g := 1) (mk_eq_mk_of_other_eq ?_), map_one, EssentialCurveClass.map_one]
    rw [(diffeoGroupEquivOther o (P : Set M)).apply_symm_apply, hD1, map_one, map_one]
  have hX : ψ '' invariantCircle ⊆ (P : Set M)ᶜ := by
    rw [← hD]
    exact image_subset_iff.2 fun x hx => (mem_compl_iff_apply D'.2.2 x).1 (hC hx)
  set X : Set ↥(P : Set M)ᶜ := Subtype.val ⁻¹' (ψ '' invariantCircle) with hXdef
  have hXc : X ∈ c := by
    have h := EssentialCurveClass.mem_map (e := off o P D') (⟨hess, rfl⟩ : _ ∈ c)
    rwa [hDc, off_image_preimage D' hC hX hD] at h
  -- it meets its image under the quarter turn at most twice
  set m := Surface.geometricIntersection X (off o P ρ '' X) with hm
  have hm2 : m ≤ 2 := by
    refine (geometricIntersection_le_encard_inter_self _ _).trans ?_
    rw [← Subtype.val_injective.encard_image]
    refine (encard_le_encard (t := {ψ Complex.I, ψ (-Complex.I)}) ?_).trans
      ((encard_insert_le _ _).trans (by rw [encard_singleton, one_add_one_eq_two]))
    rintro _ ⟨_, ⟨⟨w, hw, hwx⟩, x, ⟨z, hz, hzx⟩, rfl⟩, rfl⟩
    have hz1 : z ≠ 1 := fun h => by
      rw [mem_invariantCircle, h] at hz
      norm_num at hz
    have h : w = (z + 1) / (1 - z) := hψ.isOpenEmbedding.injective (by
      rw [hwx, ← hρ z hz1, hzx]
      rfl)
    rw [← hwx]
    exact (eq_I_or_eq_neg_I hz hw ((eq_div_iff (sub_ne_zero.2 hz1.symm)).1 h)).imp
      (congrArg ψ) (congrArg ψ)
  let T : EssentialCurveClass ↥(P : Set M)ᶜ → EssentialCurveClass ↥(P : Set M)ᶜ → Prop :=
    fun a b => ∃ C ∈ a, ∃ D ∈ b, Surface.geometricIntersection C D = m
  have : Std.Symm T := ⟨fun a b ⟨C, hC, D, hD, h⟩ =>
    ⟨D, hD, C, hC, (geometricIntersection_comm D C).trans h⟩⟩
  have hs' : ∀ {a b}, Relation.ReflTransGen T a b → Relation.ReflTransGen T b a := fun h =>
    Relation.ReflTransGen.stdSymm.symm _ _ h
  have hc := rel_map_off (o := o) (r := Relation.ReflTransGen T) ⟨fun _ => .refl, hs',
    fun h h' => h.trans h'⟩
    (fun f a b h => h.lift _ fun a b ⟨C, hC, D, hD, h⟩ => ⟨_, EssentialCurveClass.mem_map hC, _,
      EssentialCurveClass.mem_map hD, (geometricIntersection_image _ C D).trans h⟩)
    (closure_eq_top hΦ) (c := c) (by
      rintro f (rfl | rfl)
      · rw [hSc]
      · exact .single ⟨X, hXc, _, EssentialCurveClass.mem_map hXc, rfl⟩)
  have key : ∀ a b, Relation.ReflTransGen T a b := fun a b => by
    obtain ⟨f, rfl⟩ := exists_map_off_eq o hM hP c a
    obtain ⟨g, rfl⟩ := exists_map_off_eq o hM hP c b
    exact (hs' (hc f)).trans (hc g)
  have hm' : m = 2 := hm2.antisymm (hs.le_of_forall_reflTransGen key)
  have : Nonempty (EssentialCurveClass ↥(P : Set M)ᶜ) := ⟨c⟩
  refine fun G hG => ⟨fun a b => ?_⟩
  induction key a b with
  | refl => exact .refl a
  | @tail b d _ hbd ih =>
    obtain ⟨C, hC, D, hD, h⟩ := hbd
    by_cases hne : b = d
    · exact hne ▸ ih
    · exact ih.trans (hG b d hne C hC D hD (h.trans hm')).reachable

end FurtherTheorems.CurveGraphDiameter
