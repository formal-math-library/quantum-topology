/-
Kirby values beside a circle round a straight row, and values pulled back along motions.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.SphereFormula
import Canon.Homfly.GraphBasis.Proofs.Trade.SurgeryValue
import Canon.Lyubashenko.Proofs.Bichrome.CubeSubstitution
import Canon.Lyubashenko.Proofs.Bichrome.EncircledRow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DilationTransfer
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.JoinBands

/-!
# A circle of Kirby colour round a row

The closed value of a connected cobordism is read from the graph of any reading beside its link
in the Kirby colour.  A flat circle of framing number zero of Kirby colour round a straight row
is cut by every pair of families of coupons that cuts it in words, and a motion of space that
carries one framed link onto another pulls graphs back with the same values.

## Main results

* `SkeinStructure.GraphBasis.closedValue_eq_kirbyValue_link`
* `SkeinStructure.GraphBasis.kirbyValue_eq_of_isIsotopic_redLoops`
* `SkeinStructure.GraphBasis.kirbyValue_bundleCircle`
* `SkeinStructure.GraphBasis.exists_kirbyValue_pullback`
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Set Function Real
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel Canon.SlicedTangle
open BordismB RibbonGraphB DGGPR DGGPR.Spanning

noncomputable section

namespace SkeinStructure.GraphBasis

universe w v u

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [IsModularCategory k C]
  [Fintype (Canon.SimpleClass C)]

/-- If the graphs with the two links in every single colour are isotopic, then the values with the
links in the Kirby colour are equal. -/
theorem kirbyValue_eq_of_isIsotopic_redLoops {G G' : ClosedGraph C} {L L' : SpatialFramedLink}
    (hd : Disjoint L.toFramedLink.image G.1.image)
    (hd' : Disjoint L'.toFramedLink.image G'.1.image)
    (h : ∀ ρ, (redLoops ρ G L hd).IsIsotopic (redLoops ρ G' L' hd')) :
    RibbonValue.kirbyValue k G L = RibbonValue.kirbyValue k G' L' := by
  have := infinite_obj_of_isFusionCategory k (C := C)
  obtain ⟨ρ, hρ⟩ :=
    ((finite_range G.1.loopColour).union (finite_range G'.1.loopColour)).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_union, mem_range, not_or, not_exists] at hρ
  have e := kirbyValue_eq_of_isIsotopic (k := k) ρ (h ρ)
  rwa [redLoops, redLoops, kirbyValue_withLoops_of_forall_ne hρ.1,
    kirbyValue_withLoops_of_forall_ne hρ.2] at e

/-- **A circle of Kirby colour round a row is cut.**  A graph `G` is straight on a row `s` through
the cube, the link `L` misses the column of the row, and `L'` is `L` with a flat circle `K` of
framing number zero round the row.  If the circle round `s` in the Kirby colour is the dimension
of the category times the sum of the pairs of coupons `y n`, `x n`, then the value with `L'` is
this dimension times the sum of the values with `L` of the graphs `G' n` that agree with `G` off
the cube and show these two coupons in it. -/
theorem kirbyValue_bundleCircle {s : List (TangleEnd C)} {A : Type*} [Fintype A]
    {y : A → (Lyubashenko.Contraction.lineObj s ⟶ 𝟙_ C)}
    {x : A → (𝟙_ C ⟶ Lyubashenko.Contraction.lineObj s)}
    (hcut : ∑ a : Canon.SimpleClass C, qdim k a.rep •
        (SlicedTangle.encircling (Coupon := CouponColour C) true s a.rep).eval _root_.id
          (fun _ _ f => f) = sphericalDim k C • ∑ n, y n ≫ x n)
    {G : ClosedGraph C} {δ : ℝ} (hδ : 0 < δ)
    (hrow : IsStraightRow (RibbonPicture.ofGraph G.1) s (Encircled.lane s.length) (-(1 + δ))
      (1 + δ)) {L K L' : SpatialFramedLink} (hK : K.numComponents = 1)
    (hcurve : ∀ i u, K.curve i u =
      !₂[3 / 4 * cos (2 * π * u), 0, -(3 / 4 * sin (2 * π * u))])
    (hframe : ∀ i, K.framingNumber i = 0)
    (hL : Disjoint L.toFramedLink.image (columnBox (-(1 + δ)) (1 + δ)))
    (e : Fin L'.numComponents ≃ Fin L.numComponents ⊕ Fin K.numComponents)
    (he : ∀ i, L'.toFramedLink.band i = Sum.elim L.toFramedLink.band K.toFramedLink.band (e i))
    (hd' : Disjoint L'.toFramedLink.image G.1.image) {G' : A → ClosedGraph C}
    (hd : ∀ n, Disjoint L.toFramedLink.image (G' n).1.image)
    (hout : ∀ n, (RibbonPicture.ofGraph (G' n).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ)
    (hin : ∀ n, IsDrawing ((RibbonPicture.ofGraph (G' n).1).restrict closedBox)
      ((SlicedTangle.couponDiagram (s := s) (t := []) (y n)).comp
        (SlicedTangle.couponDiagram (s := []) (t := s) (x n))))
    (hrow' : ∀ n,
      IsStraightRow (RibbonPicture.ofGraph (G' n).1) s (Encircled.lane s.length) (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (G' n).1) s (Encircled.lane s.length) 1 (1 + δ)) :
    RibbonValue.kirbyValue k G L' =
      sphericalDim k C * ∑ n, RibbonValue.kirbyValue k (G' n) L := by
  classical
  have hsplit := hd'
  rw [FramedLink.image_eq_union (L₁ := L.toFramedLink) (L₂ := K.toFramedLink) e he,
    disjoint_union_left] at hsplit
  have hcube : Disjoint L.toFramedLink.image closedBox :=
    hL.mono_right (closedBox_subset_columnBox hδ.le)
  -- the two groups of loops
  have hsum : RibbonValue.kirbyValue k G L' =
      ∑ f : Fin L.toFramedLink.numComponents → Canon.SimpleClass C,
      (∏ i, qdim k (f i).rep) * RibbonValue.kirbyValue k
        (withLoops G L.toFramedLink ((fun s : Canon.SimpleClass C => s.rep) ∘ f) hsplit.1) K := by
    refine Eq.trans ?_ (valueWithLoops_eq_sum (G := G) (L := L'.toFramedLink)
      (L₁ := L.toFramedLink) (L₂ := K.toFramedLink) e he hsplit.1 hsplit.2
      (fun s : Canon.SimpleClass C => s.rep) (fun _ s => qdim k s.rep) fun _ s => qdim k s.rep)
    refine congrArg (valueWithLoops k G L'.toFramedLink _) (funext fun i => ?_)
    cases e i <;> rfl
  rw [hsum, Finset.sum_congr rfl fun n _ => valueWithLoops_of_disjoint (hd n)
      (fun s : Canon.SimpleClass C => s.rep) (fun _ s => qdim k s.rep),
    Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine congrArg (_ * ·) ?_
  -- one colouring of the loops beside the row
  set col : Fin L.toFramedLink.numComponents → C :=
    (fun s : Canon.SimpleClass C => s.rep) ∘ f with hcol
  set R := withLoops G L.toFramedLink col hsplit.1 with hR
  have hKR : Disjoint K.toFramedLink.image R.1.image := by
    rw [hR, image_withLoops, disjoint_union_right]
    exact ⟨FramedLink.disjoint_image_parts (L := L'.toFramedLink) (L₁ := L.toFramedLink)
      (L₂ := K.toFramedLink) e he, hsplit.2⟩
  have hRrow : ∀ a b : ℝ, -(1 + δ) ≤ a → b ≤ 1 + δ →
      IsStraightRow (RibbonPicture.ofGraph R.1) s (Encircled.lane s.length) a b :=
        fun a b ha hb =>
    Lyubashenko.Bichrome.isStraightRow_withLoops (hrow.mono ha hb)
      (hL.mono_right (columnBox_subset ha hb))
  choose S hS hSout hSin using fun a : Canon.SimpleClass C => RibbonValue.exists_encircled_row R
    (hRrow (-1) 1 (by linarith) (by linarith)) K hK hcurve hframe a.rep hKR
  let T : Canon.SimpleClass C ⊕ A → ClosedGraph C :=
    Sum.elim S fun n => withLoops (G' n) L.toFramedLink col (hd n)
  let d : Canon.SimpleClass C ⊕ A → SlicedTangle C (CouponColour C) s s :=
    Sum.elim (fun a => SlicedTangle.encircling true s a.rep) fun n =>
      (SlicedTangle.couponDiagram (s := s) (t := []) (y n)).comp
        (SlicedTangle.couponDiagram (s := []) (t := s) (x n))
  have hout' : ∀ o, (RibbonPicture.ofGraph (T o).1).restrict closedBoxᶜ =
      (RibbonPicture.ofGraph R.1).restrict closedBoxᶜ := by
    rintro (a | n)
    · have hsub : closedBoxᶜ ⊆ (modelBoxᶜ : Set E3) :=
        compl_subset_compl.2 fun z hz i => (hz i).le
      show (RibbonPicture.ofGraph (S a).1).restrict _ = _
      rw [← RibbonPicture.restrict_restrict _ hsub, hSout a,
        RibbonPicture.restrict_restrict _ hsub]
    · simp only [T, R, Sum.elim_inr, RibbonValue.withLoops]
      rw [RibbonPicture.ofGraph_union, RibbonPicture.ofGraph_union, RibbonPicture.restrict_union,
        RibbonPicture.restrict_union, hout n]
  have hrow₀ : ∀ o,
      IsStraightRow (RibbonPicture.ofGraph (T o).1) s (Encircled.lane s.length) (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph (T o).1) s (Encircled.lane s.length) 1 (1 + δ) := by
    rintro (a | n)
    · have hbox : ∀ {l u : ℝ}, u ≤ -1 ∨ 1 ≤ l → columnBox l u ⊆ modelBoxᶜ :=
        fun hab z hz hm => by
          have := abs_lt.1 (hm 1)
          rcases hab with hab | hab <;> linarith [hz.2.2.1, hz.2.2.2]
      have hS' : ∀ {U : Set E3}, U ⊆ modelBoxᶜ →
          (RibbonPicture.ofGraph (S a).1).restrict U = (RibbonPicture.ofGraph R.1).restrict U :=
        fun hU => by
          rw [← RibbonPicture.restrict_restrict _ hU, hSout a, RibbonPicture.restrict_restrict _ hU]
      exact ⟨(hRrow _ _ le_rfl (by linarith)).congr (hS' (hbox (.inl le_rfl))),
        (hRrow _ _ (by linarith) le_rfl).congr (hS' (hbox (.inr le_rfl)))⟩
    · exact ⟨Lyubashenko.Bichrome.isStraightRow_withLoops (hd := hd n) (hrow' n).1
          (hL.mono_right (columnBox_subset le_rfl (by linarith))),
        Lyubashenko.Bichrome.isStraightRow_withLoops (hd := hd n) (hrow' n).2
          (hL.mono_right (columnBox_subset (by linarith) le_rfl))⟩
  have hdraw : ∀ o, IsDrawing ((RibbonPicture.ofGraph (T o).1).restrict closedBox) (d o) := by
    rintro (a | n)
    · exact hSin a
    · show IsDrawing
        ((RibbonPicture.ofGraph (withLoops (G' n) L.toFramedLink col (hd n)).1).restrict
        closedBox) (d (.inr n))
      rw [Lyubashenko.Bichrome.restrict_withLoops _ _ _ _ hcube]
      exact hin n
  have heval : ∀ n, (d (.inr n)).eval _root_.id (fun _ _ f => f) = y n ≫ x n := fun n =>
    (SlicedTangle.eval_comp _ _ _ _).trans (by
      erw [SlicedTangle.eval_couponDiagram, SlicedTangle.eval_couponDiagram]
      rfl)
  have key := sum_mul_value_eq_zero_of_substitution (k := k) T
    (Sum.elim (fun a => qdim k a.rep) fun _ => -sphericalDim k C) d
    (fun o o' => (hout' o).trans (hout' o').symm) hdraw hδ hrow₀ (by
      rw [Fintype.sum_sum_type]
      simp only [heval, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib,
        ← Finset.smul_sum]
      exact add_neg_eq_zero.2 hcut)
  simp only [Fintype.sum_sum_type, T, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
    ← Finset.mul_sum, add_neg_eq_zero] at key
  rw [← key, RibbonValue.kirbyValue, valueWithLoops_of_disjoint hKR]
  have : Unique (Fin K.toFramedLink.numComponents) :=
    have h1 : K.toFramedLink.numComponents = 1 := hK
    h1.symm ▸ inferInstanceAs (Unique (Fin 1))
  refine Fintype.sum_equiv (Equiv.funUnique (Fin K.toFramedLink.numComponents)
    (Canon.SimpleClass C)) _ _ fun g => ?_
  rw [Fintype.prod_unique]
  refine congrArg (qdim k (g default).rep * ·) ?_
  refine Eq.trans ?_ (value_eq_of_isIsotopic (k := k) (hS (g default)))
  exact congrArg (fun c => value k (withLoops R K.toFramedLink c hKR))
    (funext fun i => congrArg (fun i => (g i).rep) (Subsingleton.elim i default))

/-- **Pulling back.**  The motion `Φ` carries the curves of `L` onto those of `L'`, component by
component, and the framing numbers agree.  So a graph beside `L'`, pulled back by `Φ`, lies beside
`L` and has the same value with the links in the Kirby colour. -/
theorem exists_kirbyValue_pullback {G : ClosedGraph C} {L L' : SpatialFramedLink}
    (hn : L'.numComponents = L.numComponents) (Φ : AmbientIsotopy)
    (hc : ∀ i s, L'.curve i s = Φ.toFun 1 (L.curve (Fin.cast hn i) s))
    (hf : ∀ i, L'.framingNumber i = L.framingNumber (Fin.cast hn i))
    (hd : Disjoint L'.toFramedLink.image G.1.image) :
    ∃ _ : Disjoint L.toFramedLink.image (RibbonValue.moved G Φ.symm).1.image,
      RibbonValue.kirbyValue k (RibbonValue.moved G Φ.symm) L = RibbonValue.kirbyValue k G L' := by
  have hback : ∀ i s, Φ.symm.toFun 1 (L'.curve i s) = L.curve (Fin.cast hn i) s := fun i s => by
    rw [hc]
    exact Φ.left_inv 1 _
  have hd₀ : Disjoint L.toFramedLink.image (RibbonValue.moved G Φ.symm).1.image := by
    refine disjoint_left.2 fun z hz hm => ?_
    rw [HandleCalculus.image_toFramedLink] at hz
    rw [RibbonValue.image_moved] at hm
    obtain ⟨w, hw, rfl⟩ := hm
    obtain ⟨i, s, hi⟩ := mem_iUnion.1 hz
    refine disjoint_left.1 hd ?_ hw
    rw [HandleCalculus.image_toFramedLink]
    refine mem_iUnion.2 ⟨Fin.cast hn.symm i, s, ?_⟩
    rw [hc, show Fin.cast hn (Fin.cast hn.symm i) = i from Fin.ext rfl, hi]
    exact Φ.right_inv 1 w
  refine ⟨hd₀, (kirbyValue_eq_of_isIsotopic_redLoops hd hd₀ fun ρ => ?_).symm⟩
  refine RibbonValue.withLoops_isIsotopic_of_motion L' L (finCongr hn) Φ.symm (fun i =>
    ⟨.id, fun s => hback i s, ?_⟩) (RibbonValue.isCarriedBy_moved G Φ.symm) _ hd hd₀
  have hfr : ∀ a, IsFraming ((L'.stage Φ.symm 1).curve a) (L.framing (Fin.cast hn a)) := fun a => by
    rw [show (L'.stage Φ.symm 1).curve a = L.curve (Fin.cast hn a) from funext (hback a)]
    exact L.isFraming _
  have hnum : (⟨(L'.stage Φ.symm 1).toLink, fun a => L.framing (Fin.cast hn a), hfr⟩ :
      SpatialFramedLink).framingNumber i = (L'.stage Φ.symm 1).framingNumber i := by
    rw [L'.framingNumber_stage Φ.symm i, hf]
    exact SpatialFramedLink.framingNumber_eq_of_hasPushOffLinking
      ⟨(L'.stage Φ.symm 1).toLink, fun a => L.framing (Fin.cast hn a), hfr⟩ i (by
        show HasPushOffLinking ((L'.stage Φ.symm 1).curve i) (L.framing (Fin.cast hn i)) _
        erw [show (L'.stage Φ.symm 1).curve i = L.curve (Fin.cast hn i) from funext (hback i)]
        exact SpatialFramedLink.hasPushOffLinking_framingNumber _ _)
  have h := SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq
    (L := (L'.stage Φ.symm 1).toLink) (L'.stage Φ.symm 1).isFraming hfr i hnum.symm
  show AreFramingsHomotopic (fun s => L.curve (Fin.cast hn i) s) ((L'.stage Φ.symm 1).framing i)
    (L.framing (Fin.cast hn i))
  rw [← show (L'.stage Φ.symm 1).curve i = L.curve (Fin.cast hn i) from funext (hback i)]
  exact h

variable [∀ s : Canon.SimpleClass C, HasScalarEnd_o k s.rep] {D : k}

/-- **The closed value of a reading, beside the link in the Kirby colour.** -/
theorem closedValue_eq_kirbyValue_link
    (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
    (hS : ∀ X : C, Simple X → IsSimpleObject k X)
    (hD : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C)) {X : Closed C}
    [ConnectedSpace X.toBordismB.carrier] (M : BordismB.ClosedOrientedManifold 3)
    (f : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ M.carrier)
    (hf : X.toBordismB.orientation.Preserves M.orientation f)
    {T : InManifold C X.toBordismB.orientation} (hT : X.HasClosedGraph T)
    (Q : InManifold.Drawing C M.orientation) (hQ : Q.graph = T.mapDiffeomorph f hf)
    (RQ : Q.diagram.Realisation) (L : SpatialFramedLink)
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M.toOther.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier}
    (G : ClosedGraph C) (hd : Disjoint L.toFramedLink.image G.1.image)
    (hτ : L.toLink.HasTubeFramings τ L.framingNumber)
    (hg : L.toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ)
    (hcar : Canon.EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1
      (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
        Q.diagram.not_isFree_empty).1) :
    closedValue k (TensorCat.otherTwist C) D X = (D / gaussSumInv k C) ^ X.weight *
      ((D ^ (L.numComponents + 1))⁻¹ * (gaussSumInv k C / D) ^ ((L.sigmaPos : ℤ) - L.sigmaNeg) *
        RibbonValue.kirbyValue k G L) := by
  have := infinite_obj_of_isFusionCategory k (C := C)
  obtain ⟨ρ, hρ⟩ := (finite_range G.1.loopColour).infinite_compl.nonempty
  simp only [mem_compl_iff, mem_range, not_exists] at hρ
  rw [closedValue_eq_kirbyValue_of_reading hmod hS hD M f hf hT Q hQ RQ L G hd hτ hg hcar hρ,
    redLoops, kirbyValue_withLoops_of_forall_ne hρ]

end SkeinStructure.GraphBasis

end
