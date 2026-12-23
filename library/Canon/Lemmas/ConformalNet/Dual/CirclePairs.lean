/-
Pairs of arcs in a representation on the circle.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleStandard
import Canon.Lemmas.ConformalNet.Duality.Factors
import Canon.Lemmas.ConformalNet.TensorDefect
import Canon.Lemmas.VonNeumann.ScalarBimodule

/-!
# Pairs of arcs on the circle

The action of an arc depends only on the points of the circle. Two arcs with gaps on both sides
act as one algebra: any two normal homomorphisms into their algebras give a representation of the
spatial tensor product, which commutes with whatever commutes with both arcs.

## Main definitions

* `ConformalNet.Interval.Apart`, `ConformalNet.Interval.Separated`: arcs with disjoint interiors,
  resp. with gaps on both sides.
* `ConformalNet.Net.CircleRep.pairRep`: the representation of a pair of arcs.
* `ConformalNet.Net.CircleRep.tensorAct`: the same, for a tensor product of nets.

## Main results

* `ConformalNet.Net.CircleRep.act_map_eq`, `act_map_eq_add_four`: actions along embeddings with
  the same points on the circle agree.
* `ConformalNet.Net.CircleRep.IsVacuum.isVacuum_sector`: a criterion for vacuum sectors.
* `ConformalNet.rep_ext_of_tensor`: the factors determine a representation.
-/

open Set VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

/-- Out of an algebra identified with a tensor product, a normal representation is fixed by its
values on the two factors. -/
theorem rep_ext_of_tensor {R M N : VonNeumannAlgCat.{0}} {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G]
    (e : NormalStarAlgHom R.alg (spatialTensor M.alg N.alg))
    (he : Function.Bijective e.toStarAlgHom)
    {π π' : R.Elements →⋆ₐ[ℂ] (G →L[ℂ] G)} (hπ : IsNormalMap fun z => π z)
    (hπ' : IsNormalMap fun z => π' z)
    (hl : ∀ z x, e z = leftFactor _ x → π z = π' z)
    (hr : ∀ z y, e z = rightFactor _ y → π z = π' z) (z : R.Elements) : π z = π' z := by
  let G' : VonNeumannAlgCat.{0} := { space := G, alg := allOperators G }
  let f : NormalStarAlgHom R.alg G'.alg := .ofRep π hπ fun _ => mem_allOperators _
  let f' : NormalStarAlgHom R.alg G'.alg := .ofRep π' hπ' fun _ => mem_allOperators _
  exact congrArg Subtype.val (LinearMap.congr_fun
    ((IsOrientedHom.of_hom f).ext_of_tensor (IsOrientedHom.of_hom f') e he
      (fun z x h => Subtype.ext (hl z x h)) fun z y h => Subtype.ext (hr z y h)) z)

/-- The scalars act by scalars through every unital map. -/
theorem rep_scalar {M : VonNeumannAlgCat.{0}} {G : Type} [NormedAddCommGroup G]
    [InnerProductSpace ℂ G] [CompleteSpace G] (π : M.Elements →⋆ₐ[ℂ] (G →L[ℂ] G))
    (φ : scalarAlgebra.Elements →ₗ[ℂ] M.Elements) (h : φ 1 = 1) (x : scalarAlgebra.Elements) :
    π (φ x) = ScalarBimodule.act G x := by
  obtain ⟨c, rfl⟩ : ∃ c : ℂ, x = c • 1 := ScalarBimodule.isScalar x
  rw [LinearMap.map_smul, h, _root_.map_smul, _root_.map_one]
  exact ((_root_.map_smul (ScalarBimodule.act G) c 1).trans
    (congrArg (c • ·) (_root_.map_one (ScalarBimodule.act G)))).symm

/-- The action of the scalars commutes with everything. -/
theorem commute_scalarAct {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (x : scalarAlgebra.Elements) (t : G →L[ℂ] G) :
    Commute (ScalarBimodule.act G x) t :=
  (Commute.one_left t).smul_left _

namespace Interval

variable {P Q : Interval}

/-- Arcs of the circle of length four with disjoint interiors. -/
def Apart (P Q : Interval) : Prop :=
  (P.hi ≤ Q.lo ∧ Q.hi ≤ P.lo + 4) ∨ (Q.hi ≤ P.lo ∧ P.hi ≤ Q.lo + 4)

/-- Arcs with gaps on both sides. -/
def Separated (P Q : Interval) : Prop := P.hi < Q.lo ∧ Q.hi < P.lo + 4

/-- Being apart is symmetric. -/
theorem Apart.symm (h : P.Apart Q) : Q.Apart P := Or.symm h

/-- The first of two separated arcs is shorter than the circle. -/
theorem Separated.left_length (h : P.Separated Q) : P.hi - P.lo < 4 := by
  linarith [h.1, h.2, Q.lt]

/-- The second of two separated arcs is shorter than the circle. -/
theorem Separated.right_length (h : P.Separated Q) : Q.hi - Q.lo < 4 := by
  linarith [h.1, h.2, P.lt]

/-- An interval moved along the line. -/
def shifted (J : Interval) (c : ℝ) : Interval := ⟨J.lo + c, J.hi + c, by linarith [J.lt]⟩

/-- The translation onto the moved interval. -/
def toShifted (J : Interval) (c : ℝ) : Emb J (J.shifted c) := Emb.shift c le_rfl le_rfl

/-- The translation onto the moved interval preserves the orientation. -/
theorem isPreserving_toShifted (J : Interval) (c : ℝ) : (J.toShifted c).IsPreserving :=
  Emb.isPreserving_shift _ _ _

/-- A moved interval has the same length. -/
theorem shifted_length {J : Interval} {c l : ℝ} (h : J.hi - J.lo < l) :
    (J.shifted c).hi - (J.shifted c).lo < l := by
  show J.hi + c - (J.lo + c) < l
  linarith

end Interval

namespace Net

variable {A : Net}

namespace CircleRep

variable (C : CircleRep A)

/-- Embeddings with the same values act alike. -/
theorem act_map_eq {J P P' : Interval} (hP : P.hi - P.lo < 4) (hP' : P'.hi - P'.lo < 4)
    (g : Interval.Emb J P) (g' : Interval.Emb J P') (h : ∀ t, (g' t : ℝ) = g t)
    (x : (A.alg J).Elements) : C.act P' hP' (A.map g' x) = C.act P hP (A.map g x) := by
  obtain ⟨c, d, hc, hcd, hd, hr⟩ := g.range_eq_Icc
  obtain ⟨t, ht⟩ := hr.ge (left_mem_Icc.2 hcd.le)
  obtain ⟨u, hu⟩ := hr.ge (right_mem_Icc.2 hcd.le)
  have hc' : P'.lo ≤ c := le_of_le_of_eq ((g' t).2.1.trans (h t).le) ht
  have hd' : d ≤ P'.hi := le_of_eq_of_le hu.symm ((h u).ge.trans (g' u).2.2)
  let L : Interval := ⟨c, d, hcd⟩
  have hL : L.hi - L.lo < 4 := by show d - c < 4; linarith
  rw [← A.map_map_eq (Interval.Emb.incl (I := L) hc hd) (g.corestrict L hr.le) g (fun _ => rfl),
    C.act_incl hL hP _ (fun _ => rfl),
    ← A.map_map_eq (Interval.Emb.incl (I := L) hc' hd') (g.corestrict L hr.le) g'
      (fun v => (h v).symm),
    C.act_incl hL hP' _ (fun _ => rfl)]

/-- Embeddings with values that differ by four act alike. -/
theorem act_map_eq_add_four {J P P' : Interval} (hP : P.hi - P.lo < 4)
    (hP' : P'.hi - P'.lo < 4) (g : Interval.Emb J P) (g' : Interval.Emb J P')
    (h : ∀ t, (g' t : ℝ) = g t + 4) (x : (A.alg J).Elements) :
    C.act P' hP' (A.map g' x) = C.act P hP (A.map g x) := by
  obtain ⟨c, d, hc, hcd, hd, hr⟩ := g.range_eq_Icc
  obtain ⟨t, ht⟩ := hr.ge (left_mem_Icc.2 hcd.le)
  obtain ⟨u, hu⟩ := hr.ge (right_mem_Icc.2 hcd.le)
  have ht' : (g t : ℝ) = c := ht
  have hu' : (g u : ℝ) = d := hu
  have hc' : P'.lo ≤ c + 4 := by
    have := (g' t).2.1
    rw [h t, ht'] at this
    exact this
  have hd' : d + 4 ≤ P'.hi := by
    have := (g' u).2.2
    rw [h u, hu'] at this
    exact this
  let L : Interval := ⟨c, d, hcd⟩
  have hL : L.hi - L.lo < 4 := by show d - c < 4; linarith
  rw [← A.map_map_eq (Interval.Emb.incl (I := L) hc hd) (g.corestrict L hr.le) g (fun _ => rfl),
    C.act_incl hL hP _ (fun _ => rfl),
    ← A.map_map_eq (Interval.Emb.shift (I := L) 4 hc' hd') (g.corestrict L hr.le) g'
      (fun v => (h v).symm),
    C.act_translate hL hP' _ (fun _ => rfl)]

/-- An embedding that fixes the points acts as its source. -/
theorem act_map_eq_act {J P : Interval} (hJ : J.hi - J.lo < 4) (hP : P.hi - P.lo < 4)
    (g : Interval.Emb J P) (h : ∀ t, (g t : ℝ) = t) (x : (A.alg J).Elements) :
    C.act P hP (A.map g x) = C.act J hJ x :=
  C.act_incl hJ hP g h x

/-- Arcs that are apart commute. -/
theorem act_comm_of_apart {P Q : Interval} (hP : P.hi - P.lo < 4) (hQ : Q.hi - Q.lo < 4)
    (h : P.Apart Q) (x : (A.alg P).Elements) (y : (A.alg Q).Elements) :
    Commute (C.act P hP x) (C.act Q hQ y) := by
  rcases h with h | h
  · exact C.act_comm hP hQ h.1 h.2 x y
  · exact (C.act_comm hQ hP h.1 h.2 y x).symm

section Pair

variable (hA : A.IsConformal) {M N M' N' : VonNeumannAlgCat.{0}} {P Q P' Q' : Interval}
  (h : P.Separated Q) (a : NormalStarAlgHom M.alg (A.alg P).alg)
  (b : NormalStarAlgHom N.alg (A.alg Q).alg)

include hA in
/-- Separated arcs give a representation of a spatial tensor product. -/
theorem exists_pairRep :
    ∃ π : (tensorAlg M N).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space), IsNormalMap (fun z => π z) ∧
      (∀ x, π (leftFactor _ x) = C.act P h.left_length (a x)) ∧
      ∀ y, π (rightFactor _ y) = C.act Q h.right_length (b y) := by
  obtain ⟨Φ, hΦ, hl, hr⟩ := C.exists_rep_spatialTensor hA h.left_length h.right_length h.1 h.2
  obtain ⟨Ψ, hΨl, hΨr⟩ := NormalStarAlgHom.exists_tensor a b
  exact ⟨Φ.comp Ψ.toStarAlgHom, hΦ.comp Ψ, fun x => (congrArg Φ (hΨl x)).trans (hl _),
    fun y => (congrArg Φ (hΨr y)).trans (hr _)⟩

/-- The representation of a pair of separated arcs. -/
def pairRep : (tensorAlg M N).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
  (C.exists_pairRep hA h a b).choose

/-- The representation of a pair is normal. -/
theorem pairRep_normal : IsNormalMap fun z => C.pairRep hA h a b z :=
  (C.exists_pairRep hA h a b).choose_spec.1

/-- The first factor acts on the first arc. -/
theorem pairRep_left (x : M.Elements) :
    C.pairRep hA h a b (leftFactor _ x) = C.act P h.left_length (a x) :=
  (C.exists_pairRep hA h a b).choose_spec.2.1 x

/-- The second factor acts on the second arc. -/
theorem pairRep_right (y : N.Elements) :
    C.pairRep hA h a b (rightFactor _ y) = C.act Q h.right_length (b y) :=
  (C.exists_pairRep hA h a b).choose_spec.2.2 y

/-- What commutes with both arcs commutes with the pair. -/
theorem commute_pairRep {S : Set (C.space →L[ℂ] C.space)} (hS : ∀ t ∈ S, star t ∈ S)
    (hl : ∀ u, ∀ t ∈ S, Commute t (C.act P h.left_length u))
    (hr : ∀ u, ∀ t ∈ S, Commute t (C.act Q h.right_length u)) (z : (tensorAlg M N).Elements) :
    ∀ t ∈ S, Commute t (C.pairRep hA h a b z) :=
  (mem_ofCommutant_of_star_mem hS).1 <| IsNormalMap.apply_mem_of_generators
    (M := spatialTensor M.alg N.alg) (S := tensorGenerators M.alg N.alg) le_rfl
    (C.pairRep hA h a b) (C.pairRep_normal hA h a b) (ofCommutant S) (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · refine ⟨leftFactor _ ⟨x, hx⟩, rfl,
          (mem_ofCommutant_of_star_mem hS).2 fun t ht => ?_⟩
        have h' := hl (a ⟨x, hx⟩) t ht
        rw [← C.pairRep_left hA h a b] at h'
        exact h'.eq
      · refine ⟨rightFactor _ ⟨y, hy⟩, rfl,
          (mem_ofCommutant_of_star_mem hS).2 fun t ht => ?_⟩
        have h' := hr (b ⟨y, hy⟩) t ht
        rw [← C.pairRep_right hA h a b] at h'
        exact h'.eq) z

/-- An arc apart from both arcs of a pair commutes with the pair. -/
theorem commute_act_pairRep {R : Interval} (hR : R.hi - R.lo < 4) (hP : R.Apart P)
    (hQ : R.Apart Q) (u : (A.alg R).Elements) (z : (tensorAlg M N).Elements) :
    Commute (C.act R hR u) (C.pairRep hA h a b z) :=
  C.commute_pairRep hA h a b (S := Set.range (C.act R hR))
    (by rintro _ ⟨v, rfl⟩; exact ⟨star v, StarHomClass.map_star _ _⟩)
    (by rintro v _ ⟨u, rfl⟩; exact C.act_comm_of_apart _ _ hP u v)
    (by rintro v _ ⟨u, rfl⟩; exact C.act_comm_of_apart _ _ hQ u v) z _ ⟨u, rfl⟩

/-- Two pairs of arcs that are apart from one another commute. -/
theorem commute_pairRep_pairRep (h' : P'.Separated Q')
    (a' : NormalStarAlgHom M'.alg (A.alg P').alg) (b' : NormalStarAlgHom N'.alg (A.alg Q').alg)
    (h₁ : P'.Apart P) (h₂ : P'.Apart Q) (h₃ : Q'.Apart P) (h₄ : Q'.Apart Q)
    (z' : (tensorAlg M' N').Elements) (z : (tensorAlg M N).Elements) :
    Commute (C.pairRep hA h' a' b' z') (C.pairRep hA h a b z) :=
  (C.commute_pairRep hA h' a' b' (S := Set.range (C.pairRep hA h a b))
    (by rintro _ ⟨v, rfl⟩; exact ⟨star v, StarHomClass.map_star _ _⟩)
    (by rintro u _ ⟨v, rfl⟩; exact (C.commute_act_pairRep hA h a b _ h₁ h₂ u v).symm)
    (by rintro u _ ⟨v, rfl⟩; exact (C.commute_act_pairRep hA h a b _ h₃ h₄ u v).symm)
    z' _ ⟨z, rfl⟩).symm

end Pair

section TensorAct

variable (hA : A.IsConformal) {A₁ A₂ T : Net} (τ : TensorProduct A₁ A₂ T) {K P Q : Interval}
  (h : P.Separated Q) (a : NormalStarAlgHom (A₁.alg K).alg (A.alg P).alg)
  (b : NormalStarAlgHom (A₂.alg K).alg (A.alg Q).alg)

/-- A tensor product of nets acting on a pair of arcs. -/
def tensorAct : (T.alg K).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
  (C.pairRep hA h (M := A₁.alg K) (N := A₂.alg K) a b).comp (τ.iso K).toStarAlgHom

/-- This action is normal. -/
theorem tensorAct_normal : IsNormalMap fun z => C.tensorAct hA τ h a b z :=
  (C.pairRep_normal hA h a b).comp (τ.iso K)

/-- On the first factor. -/
theorem tensorAct_first (x : (A₁.alg K).Elements) :
    C.tensorAct hA τ h a b (τ.first K x) = C.act P h.left_length (a x) :=
  (congrArg (C.pairRep hA h a b) (τ.iso_first K x)).trans (C.pairRep_left hA h a b x)

/-- On the second factor. -/
theorem tensorAct_second (y : (A₂.alg K).Elements) :
    C.tensorAct hA τ h a b (τ.second K y) = C.act Q h.right_length (b y) :=
  (congrArg (C.pairRep hA h a b) (τ.iso_second K y)).trans (C.pairRep_right hA h a b y)

/-- The action is fixed by its values on the two factors. -/
theorem eq_tensorAct (π : (T.alg K).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space))
    (hπ : IsNormalMap fun z => π z)
    (h₁ : ∀ x, π (τ.first K x) = C.act P h.left_length (a x))
    (h₂ : ∀ y, π (τ.second K y) = C.act Q h.right_length (b y)) (z : (T.alg K).Elements) :
    π z = C.tensorAct hA τ h a b z := by
  refine rep_ext_of_tensor (τ.iso K) (τ.bijective K) hπ (C.tensorAct_normal hA τ h a b)
    (fun w x hw => ?_) (fun w y hw => ?_) z
  · rw [show w = τ.first K x from (τ.bijective K).1 (hw.trans (τ.iso_first K x).symm), h₁,
      C.tensorAct_first]
  · rw [show w = τ.second K y from (τ.bijective K).1 (hw.trans (τ.iso_second K y).symm), h₂,
      C.tensorAct_second]

end TensorAct

variable {C}

/-- A sector on which the halves act as on a vacuum representation, through an isomorphism with
the algebra of the upper half, is a vacuum sector. -/
theorem IsVacuum.isVacuum_sector (hC : C.IsVacuum) {B B' : Net} {D : BicolouredNet B B'}
    (H : Sector D D)
    (φ : NormalStarAlgHom (D.alg BiInterval.standard).alg (A.alg upperHalf).alg)
    (hφ : Function.Bijective φ.toStarAlgHom) (W : C.space ≃ₗᵢ[ℂ] H.space)
    (hu : ∀ x v, W (C.act upperHalf upperHalf_length (φ x) v) =
      H.upper _ BiInterval.isUpper_standard x (W v))
    (hl : ∀ y v, W (C.act lowerHalf lowerHalf_length (A.map toLowerHalf (φ y)) v) =
      H.lower _ BiInterval.isLower_standard_reverse (D.map BiInterval.standard.flip y) (W v)) :
    H.IsVacuum := by
  obtain ⟨S, U, hU, hR⟩ := hC
  refine ⟨S.pullback φ hφ, U.trans W, fun x ξ => ?_, fun y ξ => ?_⟩
  · show W (U (S.rep (φ x) ξ)) = H.upper _ BiInterval.isUpper_standard x (W (U ξ))
    exact (congrArg W (hU _ _)).trans (hu _ _)
  · show W (U ((S.right (φ y)).unop ξ)) =
      H.lower _ BiInterval.isLower_standard_reverse (D.map BiInterval.standard.flip y) (W (U ξ))
    exact (congrArg W (hR _ _)).trans (hl _ _)

end CircleRep

end Net

end ConformalNet
