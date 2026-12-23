import Canon.FoamCategories.Webster.Proofs.CapAction
import Canon.FoamCategories.Webster.Proofs.CapBoxLoops
import Canon.FoamCategories.Webster.Proofs.CapGaps
import Canon.FoamCategories.Webster.Proofs.CapSpan

/-!
# The bimodule of a coevaluation evaluated on the boxes

Send a cap with its maximum at `x` and `z` below it to the class of `z` in the frame at `x`,
carried to the last gap. The algebra above acts on these classes, so this is a map on all of
`T^λ ⊗ T^{λ⁺}`. It takes the cap at one place with `z` below to zero only for the `z` that the box
kills, and it vanishes on the relations (Webster, Lemma 7.17).

## Main definitions

* `FloerLinks.Webster.placeClass`: the class of what stands below a maximum.
* `FloerLinks.Webster.capEval`: the evaluation.

## Main statements

* `FloerLinks.Webster.capEval_capTensor`: the value on a cap.
* `FloerLinks.Webster.placeClass_eq_zero`: the box is killed.
* `FloerLinks.Webster.placeClass_passes`: a strand that passes under the cap is one diagram
  on both sides.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FloerLinks.Webster.Stendhal (CapSum capClass capAction capKilled frame frameKilled toGap
  carries_toGap Carries HasBlackEdges HasFrameLoops isGap_gapPos gapPos slide slideBack)

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) (w : List I) [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = capContent C w lamPlus j)
  (hQ : IsParameterPolynomials C Q)

variable (lamPlus j μ) in
/-- The sum of the boxes over the arrangements above, for the box of the cap. -/
abbrev BoxSum : Type _ :=
  CapSum hQ.toOther lamPlus μ (boxRelations C Q D w lamPlus j hg hQ)

/-- The class of a diagram of words below a maximum, carried to the last gap. -/
def placedClass (s : I → kˣ) (x : CapPlace lamPlus j ν) :
    Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g) →ₗ[k]
      BoxSum C Q D w lamPlus j μ hg hQ :=
  capClass _ (x.triple.toTriple hν) ∘ₗ
    LinearMap.mulLeft k (toGap hQ.toOther lamPlus g j s (x.triple.toTriple hν) (x.pos + j))

variable {C Q D w} {s : I → kˣ}

omit [Fintype I] [DecidableEq I] in
/-- What is killed in the frame of a maximum has class zero. -/
theorem placedClass_eq_zero {x : CapPlace lamPlus j ν}
    {y : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)}
    (hy : y ∈ frameKilled hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
      (isGap_pos_add hν x)) : placedClass C Q D w hν hg hQ s x y = 0 :=
  Stendhal.capClass_eq_zero.2
    (carries_toGap (hasBlackEdges_boxRelations hg hQ) (isGap_pos_add hν x) y hy)

omit [Fintype I] [DecidableEq I] in
/-- Diagrams with one image below the cap have one class. -/
theorem placedClass_congr {x : CapPlace lamPlus j ν}
    {y y' : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)}
    (h : toBelow C Q w lamPlus j hν hg hQ y - toBelow C Q w lamPlus j hν hg hQ y' ∈
      boxKilled C Q D w x) :
    placedClass C Q D w hν hg hQ s x y = placedClass C Q D w hν hg hQ s x y' := by
  rw [← sub_eq_zero, ← map_sub]
  exact placedClass_eq_zero hν hg hQ ((mem_frameKilled_iff hν hg hQ x _).2 (by rwa [map_sub]))

variable (C Q D w) in
/-- The class of what stands below a maximum. -/
def placeClass (s : I → kˣ) (x : CapPlace lamPlus j ν) :
    TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₗ[k]
      BoxSum C Q D w lamPlus j μ hg hQ where
  toFun z := placedClass C Q D w hν hg hQ s x
    (Function.surjInv (toBelow_surjective hν hg hQ) z)
  map_add' z z' := by
    rw [← map_add]
    exact placedClass_congr hν hg hQ (by
      simp only [map_add, Function.surjInv_eq (toBelow_surjective hν hg hQ), sub_self]
      exact zero_mem _)
  map_smul' c z := by
    rw [RingHom.id_apply, ← map_smul]
    exact placedClass_congr hν hg hQ (by
      simp only [map_smul, Function.surjInv_eq (toBelow_surjective hν hg hQ), sub_self]
      exact zero_mem _)

omit [Fintype I] [DecidableEq I] in
/-- The class of the image of a diagram of words. -/
theorem placeClass_toBelow (x : CapPlace lamPlus j ν)
    (y : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)) :
    placeClass C Q D w hν hg hQ s x (toBelow C Q w lamPlus j hν hg hQ y) =
      placedClass C Q D w hν hg hQ s x y :=
  placedClass_congr hν hg hQ (by
    rw [Function.surjInv_eq (toBelow_surjective hν hg hQ), sub_self]; exact zero_mem _)

omit [Fintype I] [DecidableEq I] in
/-- What the box kills has class zero. -/
theorem placeClass_eq_zero {x : CapPlace lamPlus j ν} {z}
    (hz : z ∈ boxKilled C Q D w x) : placeClass C Q D w hν hg hQ s x z = 0 := by
  obtain ⟨y, hy, rfl⟩ := exists_toBelow_eq_of_mem_boxKilled hν hg hQ x hz
  rw [placeClass_toBelow, placedClass_eq_zero hν hg hQ hy]

omit [Fintype I] [DecidableEq I] in
/-- Only the arrangements between the red ends are seen. -/
theorem placeClass_capIdem_mul (x : CapPlace lamPlus j ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    placeClass C Q D w hν hg hQ s x (capIdem C Q w x * z) = placeClass C Q D w hν hg hQ s x z := by
  symm
  rw [← sub_eq_zero, ← map_sub]
  refine placeClass_eq_zero hν hg hQ ?_
  have := (boxKilled C Q D w x).smul_mem (MulOpposite.op z)
    (Submodule.subset_span (Set.mem_insert _ _))
  rwa [op_smul_eq_mul, sub_mul, one_mul] at this

omit [Fintype I] [DecidableEq I] in
/-- A diagram that carries one frame to another is seen through the arrangements between the red
ends. -/
theorem placeClass_toBelow_mul_capIdem {x y : CapPlace lamPlus j ν}
    {f : Canon.StendhalAlgebra hQ.toOther lamPlus (μ + g)}
    (hf : Carries hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
      (isGap_pos_add hν x) (isGap_pos_add hν y) f)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    placeClass C Q D w hν hg hQ s y
        (toBelow C Q w lamPlus j hν hg hQ f * capIdem C Q w x * z) =
      placeClass C Q D w hν hg hQ s y (toBelow C Q w lamPlus j hν hg hQ f * z) := by
  obtain ⟨u, hu⟩ := toBelow_surjective hν hg hQ (capIdem C Q w x * z)
  obtain ⟨v, rfl⟩ := toBelow_surjective hν hg hQ z
  rw [mul_assoc, ← hu, ← map_mul, ← map_mul, placeClass_toBelow, placeClass_toBelow]
  symm
  rw [← sub_eq_zero, ← map_sub, ← mul_sub]
  refine placedClass_eq_zero hν hg hQ (hf _ ((mem_frameKilled_iff hν hg hQ x _).2 ?_))
  rw [map_sub, hu]
  have := (boxKilled C Q D w x).smul_mem (MulOpposite.op (toBelow C Q w lamPlus j hν hg hQ v))
    (Submodule.subset_span (Set.mem_insert _ _))
  rwa [op_smul_eq_mul, sub_mul, one_mul] at this

variable (C Q D w) in
/-- The class of the generator of the bimodule with an element below it. -/
def unitClass (s : I → kˣ) : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₗ[k]
    BoxSum C Q D w lamPlus j μ hg hQ :=
  ∑ᶠ x : CapPlace lamPlus j ν, placeClass C Q D w hν hg hQ s x

variable {hs : HasFrameLoops hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) s μ}

variable (C Q D w) in
/-- **The evaluation**: a diagram above times the generator times an element below. -/
def capEval (s : I → kˣ)
    (hs : HasFrameLoops hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) s μ) :
    TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) →ₗ[k]
      BoxSum C Q D w lamPlus j μ hg hQ :=
  TensorProduct.lift (LinearMap.compl₂
    ((capAction hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
        (hasBlackEdges_boxRelations hg hQ) hs).comp
      (TensorProductAlgebra.otherEquiv hQ (lamPlus ∘ gapSkip j) hν).toAlgHom).toLinearMap
    (unitClass C Q D w hν hg hQ s ∘ₗ TensorProductAlgebra.flip Q lamPlus))

variable (C Q D w) in
/-- The action of a diagram above on the classes. -/
def topAction (s : I → kˣ)
    (hs : HasFrameLoops hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ) s μ) :
    TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν →ₐ[k]
      Module.End k (BoxSum C Q D w lamPlus j μ hg hQ) :=
  (capAction hQ.toOther lamPlus (boxRelations C Q D w lamPlus j hg hQ)
    (hasBlackEdges_boxRelations hg hQ) hs).comp
      (TensorProductAlgebra.otherEquiv hQ (lamPlus ∘ gapSkip j) hν).toAlgHom

omit [Fintype I] [DecidableEq I] in
/-- The value on a pure tensor. -/
theorem capEval_tmul (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (b : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capEval C Q D w hν hg hQ s hs (a ⊗ₜ b) = topAction C Q D w hν hg hQ s hs a
      (unitClass C Q D w hν hg hQ s (TensorProductAlgebra.flip Q lamPlus b)) := rfl

open scoped Classical in
omit [Fintype I] [DecidableEq I] in
/-- An idempotent above projects on its arrangement. -/
theorem topAction_idem (t : StendhalTriple (lamPlus ∘ gapSkip j) ν) (x : CapPlace lamPlus j ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    topAction C Q D w hν hg hQ s hs (TensorProductAlgebra.idem Q _ t)
        (placeClass C Q D w hν hg hQ s x z) =
      if t = x.triple then placeClass C Q D w hν hg hQ s x z else 0 := by
  classical
  show capAction _ _ _ _ hs (TensorProductAlgebra.otherEquiv hQ (lamPlus ∘ gapSkip j) hν
    (TensorProductAlgebra.idem Q _ t)) _ = _
  rw [TensorProductAlgebra.otherEquiv_idem]
  refine (Stendhal.capAction_e_single _ _).trans ?_
  exact if_congr ((tripleEquiv (lam := lamPlus ∘ gapSkip j) hν).injective.eq_iff' rfl) rfl rfl

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The boxes at two places over one arrangement are apart. -/
theorem capIdem_mul_capIdem_of_ne {x y : CapPlace lamPlus j ν} (ht : x.triple = y.triple)
    (hne : x ≠ y) : capIdem C Q w x * capIdem C Q w y = 0 := by
  classical
  conv_lhs => rw [capIdem.eq_def C Q w y, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans (Finset.sum_eq_zero fun t _ => ?_)
  exact capIdem_mul_idem_eq_zero x (.inl fun h => hne (capPlace_ext ht
    (h.symm.trans (insertTriple_kappa_middle y t).2.1)))

omit [Fintype I] [DecidableEq I] in
/-- The value on a cap. -/
theorem capEval_capTensor (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν) (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capEval C Q D w hν hg hQ s hs (capTensor C Q w a x z) =
      topAction C Q D w hν hg hQ s hs a (placeClass C Q D w hν hg hQ s x z) := by
  classical
  let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  rw [capTensor, capEval_tmul, TensorProductAlgebra.flip_flip, map_mul, Module.End.mul_apply,
    unitClass, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum]
  congr 1
  rw [Finset.sum_eq_single x]
  · rw [topAction_idem, if_pos rfl, placeClass_capIdem_mul]
  · intro y _ hy
    rw [topAction_idem]
    split_ifs with ht
    swap
    · rfl
    rw [← placeClass_capIdem_mul, ← mul_assoc, capIdem_mul_capIdem_of_ne ht.symm hy, zero_mul,
      map_zero]
  · simp

omit [Fintype I] [DecidableEq I] in
/-- The value on a cap with a straight diagram above. -/
theorem capEval_capTensor_one (x : CapPlace lamPlus j ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capEval C Q D w hν hg hQ s hs (capTensor C Q w 1 x z) =
      placeClass C Q D w hν hg hQ s x z := by
  rw [capEval_capTensor, map_one, Module.End.one_apply]

omit [Fintype I] [DecidableEq I] in
/-- A diagram above acts on the value. -/
theorem capEval_tmul_one_mul (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (u : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capEval C Q D w hν hg hQ s hs ((a ⊗ₜ[k] 1) * u) =
      topAction C Q D w hν hg hQ s hs a (capEval C Q D w hν hg hQ s hs u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    rw [show (a ⊗ₜ[k] (1 : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))) *
        (b ⊗ₜ[k] c) = (a * b) ⊗ₜ[k] c from (tmul_mul_tmul_eq _ _ _ _).trans (by rw [one_mul]),
      capEval_tmul, capEval_tmul, map_mul, Module.End.mul_apply]
  | add u u' h h' => rw [mul_add, map_add, map_add, map_add, h, h']

omit [Fintype I] [DecidableEq I] in
/-- A diagram inserted at a maximum is its placed diagram there. -/
theorem placeClass_insertDiagram_mul (x : CapPlace lamPlus j ν)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    placeClass C Q D w hν hg hQ s x (insertDiagram x v * z) =
      placeClass C Q D w hν hg hQ s x (toBelow C Q w lamPlus j hν hg hQ
        ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
          (StendhalAlgebra.toOther hQ _ hg (StendhalAlgebra.mk Q _ v))) * z) := by
  obtain ⟨h₁, h₂⟩ := insertDiagram_mul_toBelow_unit hν hg hQ x v
  rw [← h₁, h₂.eq, ← sub_eq_zero, ← map_sub]
  refine placeClass_eq_zero hν hg hQ ?_
  have := (boxKilled C Q D w x).smul_mem (MulOpposite.op (insertDiagram x v * z))
    (one_sub_toBelow_unit_mem (D := D) hν hg hQ x)
  rwa [op_smul_eq_mul, sub_mul, one_mul, ← mul_assoc] at this

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
/-- The placed diagrams in two equal frames agree. -/
theorem hom_frame_congr {W W' : Canon.Stendhal.Triple μ l} {p p' : ℕ}
    (h : W.IsGap j p) (h' : W'.IsGap j p') (hW : W = W') (hp : p = p')
    (r : Canon.StendhalAlgebra hQ.toOther (Stendhal.boxLabels lamPlus j) g) :
    (frame lamPlus g h).hom hQ.toOther r = (frame lamPlus g h').hom hQ.toOther r := by
  subst hW hp
  rfl

omit [Fintype I] [DecidableEq I] in
/-- A black strand that passes under the cap is one diagram on both sides. -/
theorem placeClass_passes (hs : HasFrameLoops hQ.toOther lamPlus
      (boxRelations C Q D w lamPlus j hg hQ) s μ) {x y : CapPlace lamPlus j ν}
    (ht : x.triple = y.triple) {b : Fin (Multiset.card ν)} (hp : x.Passes y b)
    (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j)))
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    placeClass C Q D w hν hg hQ s x (insertDiagram x v * (chainFromRight C Q w x y * z)) =
        placeClass C Q D w hν hg hQ s y (insertDiagram y v * z) ∧
      placeClass C Q D w hν hg hQ s y (insertDiagram y v * (chainFromLeft C Q w x * z)) =
        (s (x.triple.seq b) : k) •
          placeClass C Q D w hν hg hQ s x (insertDiagram x v * z) := by
  have hR : HasBlackEdges (boxRelations C Q D w lamPlus j hg hQ) :=
    hasBlackEdges_boxRelations hg hQ
  have hi := getElem?_toTriple_passes hν ht hp
  have hpos : y.pos + (j : ℕ) = x.pos + j + 1 := by
    obtain ⟨h₀, h₁⟩ := hp
    omega
  have hW : y.triple.toTriple hν = x.triple.toTriple hν := by rw [ht]
  have h := isGap_pos_add hν x
  have h' : (x.triple.toTriple hν).IsGap j (x.pos + j + 1) := hW ▸ hpos ▸ isGap_pos_add hν y
  have hins : ∀ (u : CapPlace lamPlus j ν) z',
      placeClass C Q D w hν hg hQ s u (insertDiagram u v * z') =
        placeClass C Q D w hν hg hQ s u (insertDiagram u v * (capIdem C Q w u * z')) := by
    intro u z'
    rw [← sub_eq_zero, ← map_sub]
    exact placeClass_eq_zero hν hg hQ (insertDiagram_mul_sub_mem hν hg hQ v z')
  set r := StendhalAlgebra.toOther hQ (capPair lamPlus j) hg (StendhalAlgebra.mk Q _ v)
  have hy : ∀ Y, placedClass C Q D w hν hg hQ s y
      ((frame lamPlus g (isGap_pos_add hν y)).hom hQ.toOther r * Y) =
      capClass (boxRelations C Q D w lamPlus j hg hQ) (x.triple.toTriple hν)
        (toGap hQ.toOther lamPlus g j s (x.triple.toTriple hν) (x.pos + j + 1) *
          ((frame lamPlus g h').hom hQ.toOther r * Y)) := fun Y => by
    rw [hom_frame_congr hQ (isGap_pos_add hν y) h' hW hpos]
    simp only [placedClass, LinearMap.comp_apply, LinearMap.mulLeft_apply, hW, hpos]
  constructor
  · obtain ⟨Y, hY⟩ := toBelow_surjective hν hg hQ (capIdem C Q w y * z)
    rw [hins, ← mul_assoc (capIdem C Q w x), capIdem_mul_chainFromRight hν hg hQ ht hp,
      mul_assoc _ (capIdem C Q w y), hins y, ← hY, placeClass_insertDiagram_mul,
      placeClass_insertDiagram_mul, ← map_mul, ← map_mul, ← map_mul, placeClass_toBelow,
      placeClass_toBelow, hy, placedClass, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    refine Stendhal.capClass_congr ?_
    have h₁ := carries_toGap (s := s) hR h _ (Stendhal.mem_frameKilled_of_badSpan hR h
      (.inl rfl) (Stendhal.slideBack_mul_hom_sub_mem (π := frame lamPlus g h')
        (π' := frame lamPlus g h) (P := hQ.toOther) rfl rfl rfl
        (Stendhal.slideBack_mul_idem_frame h h' hi) r))
    have h₂ := Stendhal.sub_mul_mem (Stendhal.toGap_succ_sub_mem hR hs h hi)
      ((frame lamPlus g h').hom hQ.toOther r * Y)
    have h₃ := Stendhal.mul_mem_frameKilled_right (neg_mem h₁) Y
    unfold Stendhal.capKilled
    convert add_mem h₂ h₃ using 1
    simp only [neg_mul, sub_mul, mul_sub, mul_assoc]
    abel
  · obtain ⟨X, hX⟩ := toBelow_surjective hν hg hQ (capIdem C Q w x * z)
    rw [hins, ← mul_assoc (capIdem C Q w y), capIdem_mul_chainFromLeft hν hg hQ ht hp,
      mul_assoc _ (capIdem C Q w x), hins x, ← hX, placeClass_insertDiagram_mul,
      placeClass_insertDiagram_mul, ← map_mul, ← map_mul, ← map_mul, placeClass_toBelow,
      placeClass_toBelow, hy, placedClass, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      ← map_smul]
    refine Stendhal.capClass_congr ?_
    rw [Stendhal.toGap_step h hi, Stendhal.gapStep_black hi]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul]
    have h₁ := carries_toGap (s := s) hR h' _ (Stendhal.mem_frameKilled_of_badSpan hR h'
      (.inr (show x.pos + j + (Canon.KLR.size g + 2) =
          x.pos + j + 1 + (Canon.KLR.size g + 2) - 1 by omega))
      (Stendhal.slide_mul_hom_sub_mem (π := frame lamPlus g h)
        (π' := frame lamPlus g h') (P := hQ.toOther) rfl rfl rfl
        (Stendhal.slide_mul_idem_frame h h' hi) r))
    have h₂ := Stendhal.mul_mem_frameKilled_right (neg_mem h₁) X
    unfold Stendhal.capKilled
    simp only [r, show (frame lamPlus g h).offset = x.pos + j from rfl] at h₂ ⊢
    convert h₂ using 1
    simp only [neg_mul, sub_mul, mul_sub, mul_assoc]
    abel

end FloerLinks.Webster

end
