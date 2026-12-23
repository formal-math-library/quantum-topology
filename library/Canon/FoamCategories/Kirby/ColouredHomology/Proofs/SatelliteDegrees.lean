/-
The homology of a Kirby-coloured satellite in renormalized degrees.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.ColouredValues
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Invariant.Assembly
import Canon.Lemmas.Lasagna.Transport.ClassPiece

/-!
# Renormalized degrees

Between classes with framing numbers of one parity the renormalizations differ by a pair of
integers, that of the periodicity of cabled homology.  A diffeomorphism of 2-handlebodies keeps
the framing number of each class whose summand is not zero, so it carries each bidegree of a
satellite, parity by parity, to the same renormalized bidegree.

## Main results

* `FoamCat.KirbyColour.exists_isRenormalizedKirbyKhR`: existence.
* `FoamCat.KirbyColour.cast_formDegree_sub`: the difference of two renormalizations.
* `FoamCat.KirbyColour.nonempty_linearEquiv_satellite`: diffeomorphic handlebodies give isomorphic
  homologies of satellites.
-/

noncomputable section

open CategoryTheory Lasagna AlgebraicTopology
open scoped Manifold ContDiff Matrix
open Metric

namespace FoamCat.KirbyColour

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A : Theory.{0} k 2}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- Without a sublink the satellite homology sums the homologies coloured by halves over all
parities. -/
theorem isRenormalizedKirbyKhR_iff {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)} :
    IsRenormalizedKirbyKhR A L H ↔
      ∃ G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
        (∀ a, IsColouredKhR A L (fun l => kirbyColourPart k (a l).val) (G a)) ∧
        ∀ P : ℚ × ℚ, Nonempty (H P ≃ₗ[k]
          ((i : {i : (Fin n → Fin 2) × (ℤ × ℤ) //
            Prod.map Int.cast Int.cast i.2 + orientationShift L (fun l => ((i.1 l).val : ℤ)) = P}) →
            G i.1.1 i.1.2)) := by
  unfold IsRenormalizedKirbyKhR sublinkLabels
  simp only [Finset.piecewise_empty]
  refine exists_congr fun G => and_congr_right fun _ => forall_congr' fun P => ?_
  let c : {i : (Fin n → Fin 2) × (ℤ × ℤ) //
      Prod.map Int.cast Int.cast i.2 + orientationShift L (fun l => ((i.1 l).val : ℤ)) = P} ≃
      {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity (∅ : Finset (Fin n)) i.1 ∧
        Prod.map Int.cast Int.cast i.2 + orientationShift L (fun l => ((i.1 l).val : ℤ)) = P} :=
    Equiv.subtypeEquivRight fun i => (and_iff_right fun l hl => absurd hl (by simp)).symm
  exact ⟨fun ⟨e⟩ => ⟨e.trans (LinearEquiv.piCongrLeft k (fun i => G i.1.1 i.1.2) c).symm⟩,
    fun ⟨e⟩ => ⟨e.trans (LinearEquiv.piCongrLeft k (fun i => G i.1.1 i.1.2) c)⟩⟩

/-- **Every framed link has a renormalized homology of its Kirby-coloured satellite.** -/
theorem exists_isRenormalizedKirbyKhR (hA : IsFoamKhRAlgebra A)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ H, IsRenormalizedKirbyKhR A L H := by
  choose G hG using fun a : Fin n → Fin 2 =>
    exists_isColouredKhR hA L fun l => kirbyColourPart k (a l).val
  exact ⟨fun P => ModuleCat.of k
    ((i : {i : (Fin n → Fin 2) × (ℤ × ℤ) //
      Prod.map Int.cast Int.cast i.2 + orientationShift L (fun l => ((i.1 l).val : ℤ)) = P}) →
      G i.1.1 i.1.2), isRenormalizedKirbyKhR_iff.2 ⟨G, hG, fun P => ⟨LinearEquiv.refl k _⟩⟩⟩

/-- The framing numbers of congruent classes have one parity. -/
theorem two_dvd_form_sub {x y : Fin n → ℤ} (h : ∀ i, (2 : ℤ) ∣ x i - y i) :
    (2 : ℤ) ∣ x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x) -
      y ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ y) := by
  choose z hz using h
  obtain rfl : x = y + (2 : ℤ) • z := funext fun i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hz i]; ring
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  exact ⟨y ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ z) +
    z ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ y) +
    2 * (z ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ z)), by ring⟩

/-- **The difference of two renormalizations** between framing numbers of one parity. -/
theorem cast_formDegree_sub {x y : Fin n → ℤ}
    (h : (2 : ℤ) ∣ x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x) -
      y ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ y)) (q : ℤ × ℤ) :
    Prod.map Int.cast Int.cast (q + (formDegree L x - formDegree L y)) + orientationShift L y =
      (Prod.map Int.cast Int.cast q : ℚ × ℚ) + orientationShift L x := by
  obtain ⟨j, hj⟩ := h
  have e : x ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ x) =
      y ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ y) + j * 2 := by linarith
  simp only [formDegree, orientationShift, e, Int.add_mul_ediv_right _ _ two_ne_zero]
  refine Prod.ext ?_ ?_ <;> push_cast [Prod.map, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub] <;> ring

/-- A product over pairs as a product of products. -/
def pairPiEquiv {ι κ : Type} (C : ι → κ → Prop) (M : ι → κ → Type) [∀ i j, AddCommGroup (M i j)]
    [∀ i j, Module k (M i j)] :
    ((i : {i : ι × κ // C i.1 i.2}) → M i.1.1 i.1.2) ≃ₗ[k]
      ((i : ι) → (j : {j : κ // C i j}) → M i j.1) where
  toFun f i j := f ⟨(i, j.1), j.2⟩
  invFun g i := g i.1.1 ⟨i.1.2, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A product over bidegrees moved by a fixed pair. -/
def piShiftEquiv {C D : ℤ × ℤ → Prop} {M N : ℤ × ℤ → Type} [∀ p, AddCommGroup (M p)]
    [∀ p, Module k (M p)] [∀ p, AddCommGroup (N p)] [∀ p, Module k (N p)] (d : ℤ × ℤ)
    (e : ∀ p, M p ≃ₗ[k] N (p + d)) (hd : ∀ p, C p ↔ D (p + d)) :
    ((p : {p // C p}) → M p.1) ≃ₗ[k] ((p : {p // D p}) → N p.1) :=
  (LinearEquiv.piCongrRight fun p : {p // C p} => e p.1).trans
    (LinearEquiv.piCongrLeft k (fun p : {p // D p} => N p.1) ((Equiv.addRight d).subtypeEquiv hd))

omit [CharZero k] in
/-- The summands of one parity in one renormalized bidegree: where the linking forms of a class and
of its image agree the bidegrees correspond, and where they differ both summands are zero. -/
theorem nonempty_linearEquiv_class {n' : ℕ}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
    {T : Knot.Tube L.toLink} {T' : Knot.Tube L'.toLink} (hper : HasPeriodicity A L')
    (hT' : L'.IsFramedBy T') {α : Fin n → ℤ} {γ β : Fin n' → ℤ}
    (hcongr : ∀ i, (2 : ℤ) ∣ γ i - β i)
    (hcarry : ∀ p, Nonempty (↥(CabledHomology.gradedPiece A T α p) ≃ₗ[k]
      ↥(CabledHomology.gradedPiece A T' γ p)))
    (hzero : α ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ α) ≠
      γ ⬝ᵥ (L'.toLink.linkingMatrix L'.framing *ᵥ γ) →
        ∀ q, Subsingleton ↥(CabledHomology.gradedPiece A T' γ q)) (P : ℚ × ℚ) :
    Nonempty
      (((p : {p : ℤ × ℤ // Prod.map Int.cast Int.cast p + orientationShift L α = P}) →
          ↥(CabledHomology.gradedPiece A T α p.1)) ≃ₗ[k]
        ((p : {p : ℤ × ℤ // Prod.map Int.cast Int.cast p + orientationShift L' β = P}) →
          ↥(CabledHomology.gradedPiece A T' β p.1))) := by
  set d := formDegree L' γ - formDegree L' β
  have hturn : ∀ p : ℤ × ℤ, Nonempty (↥(CabledHomology.gradedPiece A T' γ p) ≃ₗ[k]
      ↥(CabledHomology.gradedPiece A T' β (p + d))) := fun p => by
    obtain ⟨π⟩ := hper T' hT' γ β hcongr (p + formDegree L' γ)
    exact ⟨((LinearEquiv.ofEq _ _ (by rw [add_sub_cancel_right])).trans π).trans
      (LinearEquiv.ofEq _ _ (by rw [add_sub_assoc]))⟩
  by_cases hq : α ⬝ᵥ (L.toLink.linkingMatrix L.framing *ᵥ α) =
      γ ⬝ᵥ (L'.toLink.linkingMatrix L'.framing *ᵥ γ)
  · refine ⟨piShiftEquiv (C := fun p => Prod.map Int.cast Int.cast p + orientationShift L α = P)
      (D := fun p => Prod.map Int.cast Int.cast p + orientationShift L' β = P)
      (M := fun p => ↥(CabledHomology.gradedPiece A T α p))
      (N := fun p => ↥(CabledHomology.gradedPiece A T' β p)) d
      (fun p => (hcarry p).some.trans (hturn p).some) fun p => ?_⟩
    rw [cast_formDegree_sub (two_dvd_form_sub hcongr) p,
      show orientationShift L α = orientationShift L' γ by simp only [orientationShift, hq]]
  · have h₁ : ∀ q, Subsingleton ↥(CabledHomology.gradedPiece A T α q) := fun q =>
      (hcarry q).some.toEquiv.subsingleton_congr.2 (hzero hq q)
    have h₂ : ∀ q, Subsingleton ↥(CabledHomology.gradedPiece A T' β q) := fun q =>
      sub_add_cancel q d ▸ (hturn (q - d)).some.symm.toEquiv.subsingleton_congr.2 (hzero hq _)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

variable {n' : ℕ} {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {W' : Type} [TopologicalSpace W'] [T2Space W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] {o' : Manifold.Orientation (𝓡∂ 4) W'}
  {T : Knot.Tube L.toLink} {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin n → ℂ × ℂ → W}
  {T' : Knot.Tube L'.toLink} {g' : EuclideanSpace ℝ (Fin 4) → W'} {η' : Fin n' → ℂ × ℂ → W'}

/-- **Diffeomorphic 2-handlebodies give isomorphic homologies of satellites**, given the two-handle
formula and the periodicity.  Where the linking form of a class and that of its image agree the
renormalized bidegrees correspond; where they differ both summands are zero. -/
theorem nonempty_linearEquiv_satellite (hT : L.IsFramedBy T) (hT' : L'.IsFramedBy T')
    (h : HasCoreEquiv A T o g η) (h' : HasCoreEquiv A T' o' g' η') (hper : HasPeriodicity A L')
    (f : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (hf : o.Preserves o' f)
    {H H' : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    (hH : IsRenormalizedKirbyKhR A L H) (hH' : IsRenormalizedKirbyKhR A L' H') (P : ℚ × ℚ) :
    Nonempty (H P ≃ₗ[k] H' P) := by
  obtain ⟨κ, hκ, -⟩ := id h
  obtain ⟨κ', hκ', -⟩ := id h'
  obtain ⟨hh, Φ, hΦ, hcls, hgr⟩ := SkeinModule.exists_linearEquiv_classPiece A f hf
  obtain rfl : n = n' := by
    simpa using ((κ.symm.trans hh).trans κ').finrank_eq
  let U : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := (κ.symm.trans hh).trans κ'
  have hU : ∀ α, hh (κ.symm α) = κ'.symm (U α) := fun α => by simp [U]
  have hweight : ∀ F, ∃ G : LabelledFilling A o' (OrientedFramedLink.empty (𝓡∂ 4) W'),
      G.framingWeight = F.framingWeight ∧ Φ.toLinearMap (SkeinModule.mk F) = SkeinModule.mk G :=
    fun F => ⟨_, rfl, hΦ F⟩
  obtain ⟨σ, hσ⟩ := exists_parityEquiv U
  have hcongr : ∀ (a : Fin n → Fin 2) i,
      (2 : ℤ) ∣ U (parityClass a) i - parityClass (σ a) i := fun a i => by
    obtain ⟨y, hy⟩ := hσ a
    exact ⟨y i, by rw [hy, Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul]⟩
  have hcarry : ∀ (α : Fin n → ℤ) (p : ℤ × ℤ), Nonempty
      (↥(CabledHomology.gradedPiece A T α p) ≃ₗ[k]
        ↥(CabledHomology.gradedPiece A T' (U α) p)) := fun α p => by
    obtain ⟨e⟩ := nonempty_equiv_gradedPiece h.hasTwoHandleEquiv hκ α p
    obtain ⟨e'⟩ := nonempty_equiv_gradedPiece h'.hasTwoHandleEquiv hκ' (U α) p
    exact ⟨e.trans ((Φ.submoduleMap _).trans ((LinearEquiv.ofEq _ _
      ((Submodule.map_inf _ Φ.injective).trans (by rw [hcls, hgr, hU]))).trans e'.symm))⟩
  have hone : ∀ a : Fin n → Fin 2, Nonempty
      (((p : {p : ℤ × ℤ // Prod.map Int.cast Int.cast p + orientationShift L (parityClass a) = P}) →
          ↥(CabledHomology.gradedPiece A T (parityClass a) p.1)) ≃ₗ[k]
        ((p : {p : ℤ × ℤ //
            Prod.map Int.cast Int.cast p + orientationShift L' (parityClass (σ a)) = P}) →
          ↥(CabledHomology.gradedPiece A T' (parityClass (σ a)) p.1))) := fun a =>
    nonempty_linearEquiv_class hper hT' (hcongr a) (hcarry _) (fun hq q => by
      have hbot := classPiece_eq_bot_of_ne hT h hκ hT' h' hκ' hweight
        ((hcls _).trans (by rw [hU])) hq
      obtain ⟨e'⟩ := nonempty_equiv_gradedPiece h'.hasTwoHandleEquiv hκ' (U (parityClass a)) q
      have : Subsingleton ↥(SkeinModule.classPiece o' A (κ'.symm (U (parityClass a))) ⊓
          SkeinModule.gradedPiece A o' (OrientedFramedLink.empty (𝓡∂ 4) W') q) := by
        rw [Submodule.subsingleton_iff_eq_bot, hbot, bot_inf_eq]
      exact e'.toEquiv.subsingleton) P
  obtain ⟨G, hG, sum⟩ := isRenormalizedKirbyKhR_iff.1 hH
  obtain ⟨G', hG', sum'⟩ := isRenormalizedKirbyKhR_iff.1 hH'
  obtain ⟨e⟩ := sum P
  obtain ⟨e'⟩ := sum' P
  let C : (Fin n → Fin 2) → ℤ × ℤ → Prop := fun a p =>
    Prod.map Int.cast Int.cast p + orientationShift L (parityClass a) = P
  let C' : (Fin n → Fin 2) → ℤ × ℤ → Prop := fun a p =>
    Prod.map Int.cast Int.cast p + orientationShift L' (parityClass a) = P
  let mid : ((a : Fin n → Fin 2) → (p : {p // C a p}) → G a p.1) ≃ₗ[k]
      ((a : Fin n → Fin 2) → (p : {p // C' a p}) → G' a p.1) :=
    (LinearEquiv.piCongrRight fun a => (LinearEquiv.piCongrRight fun p : {p // C a p} =>
        ((hG a).nonempty_equiv_cabled hT p.1).some).trans ((hone a).some.trans
          (LinearEquiv.piCongrRight fun p : {p // C' (σ a) p} =>
            ((hG' (σ a)).nonempty_equiv_cabled hT' p.1).some.symm))).trans
      (LinearEquiv.piCongrLeft k (fun a : Fin n → Fin 2 => (p : {p // C' a p}) → G' a p.1) σ)
  exact ⟨e.trans (((pairPiEquiv C fun a p => ↑(G a p)).trans mid).trans
    (e'.trans (pairPiEquiv C' fun a p => ↑(G' a p))).symm)⟩

end FoamCat.KirbyColour

end
