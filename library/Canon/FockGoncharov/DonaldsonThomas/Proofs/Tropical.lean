import Canon.FockGoncharov.DonaldsonThomas.Proofs.ImageLimit
import Canon.FockGoncharov.DonaldsonThomas.Proofs.CurveCriterion
import Canon.FockGoncharov.DonaldsonThomas.Proofs.BirationalRun
import Canon.FockGoncharov.DonaldsonThomas.Proofs.GeometricRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Degeneration.Configuration
import Canon.FockGoncharov.DonaldsonThomas.Proofs.MatrixReturn
import Canon.FockGoncharov.DonaldsonThomas.Proofs.Uniqueness

/-!
# The run of rotation, Weyl group and duality is a Donaldson–Thomas transformation

At a positive point near zero the coordinates of the image in each triangle and on each diagonal
are those of the dual of the rotated triangle or quadrilateral, and these lead like the inverses
of the old ones.  So a run that gives the image has the tropical rows `-δ`.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isClusterDTSequence_of_imageAt`: the run is a DT sequence.
* `GarsideBaxter.DonaldsonThomas.exists_isClusterDTSequence_of_isSystemRun`: so the seed has one,
  and every one is this map.
-/

open Cluster Surface FockGoncharov MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*}
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- The moved weights are all weights. -/
theorem rotateIndex_injective (k : Fin 3) : Function.Injective (rotateIndex (m := m) k) :=
  fun a b h => Subtype.ext (funext fun i => by
    simpa [rotateIndex] using congrArg (fun w : TripleIndex m => w.1 (i + k)) h)

/-- The vertices inside a face have distinct weights, and none is inside another face. -/
theorem innerFaceVertex_injective :
    Function.Injective fun c : F × TripleIndex m => innerFaceVertex T c.1 c.2 := by
  rintro ⟨f, a⟩ ⟨g, b⟩ h
  rcases (mk_eq_mk_iff T).1 (Subtype.ext_iff.1 h) with e | ⟨k, -, -, -, hk, -⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
    exact Prod.ext h1 (Subtype.ext (by simpa using congrArg faceWeight h2))
  · exact absurd (by simpa using hk) ((Finset.mem_filter.1 a.2).2 (k + 2))

/-- The vertices on one side have distinct weights. -/
theorem innerSideVertex_injective {q : F × Fin 3} {hq : ∃ q', T.IsMate q q'} {a b : ℕ} {ha : 0 < a}
    {ham : a < m} {hb : 0 < b} {hbm : b < m}
    (h : innerSideVertex T q hq ha ham = innerSideVertex T q hq hb hbm) : a = b := by
  rcases (mk_eq_mk_iff T).1 (Subtype.ext_iff.1 h) with e | ⟨k, l, hne, -, hk, hl, -, -⟩
  · simpa [sideWeight_self] using
      congrArg (fun p => faceWeight p q.2) (Prod.ext_iff.1 e).2
  · have e1 : k = q.2 := add_right_cancel
      (eq_of_faceWeight_eq_zero hk (by simp [sideWeight_add_two]))
    have e2 : l = q.2 := add_right_cancel
      (eq_of_faceWeight_eq_zero hl (by simp [sideWeight_add_two]))
    exact absurd (by simp [e1, e2]) hne

/-- Every inner vertex is inside a face or on a glued side. -/
theorem exists_innerFaceVertex_or_innerSideVertex (v : InnerVertex T.side m) :
    (∃ f w, v = innerFaceVertex T f w) ∨
      ∃ q, ∃ (hq : ∃ q', T.IsMate q q') (a : ℕ) (ha : 0 < a) (ham : a < m),
        v = innerSideVertex T q hq ha ham := by
  classical
  by_contra h
  push Not at h
  refine one_ne_zero (α := ℚ) ?_
  simpa using congrFun (ext_values (T := T) (x := Pi.single v (1 : ℚ)) (y := 0)
    (fun f w => Pi.single_eq_of_ne (h.1 f w).symm _) fun q hq a ha ham => by
      rw [sideValues, sideValues, dif_pos ⟨ha, ham, hq⟩, dif_pos ⟨ha, ham, hq⟩,
        Pi.single_eq_of_ne (h.2 q hq a ha ham).symm, Pi.zero_apply]) v

/-- The coordinates of a curve with given leading exponents, changed on some vertices. -/
theorem leads_extend {ι I : Type*} {e : ι → I} (he : Function.Injective e) {w : I → ℕ}
    {r : ℝ → ι → ℝ} (hr : ∀ a, Leads (fun t => r t a) (w (e a)) 1) (j : I) :
    Leads (fun t => Function.extend e (r t) (fun j => t ^ (w j : ℤ)) j) (w j) 1 := by
  by_cases hj : ∃ a, e a = j
  · obtain ⟨a, rfl⟩ := hj
    simpa only [he.extend_apply] using hr a
  · simpa only [Function.extend_apply' _ _ _ hj, one_mul] using Leads.monomial (w j : ℤ) 1

variable [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [Fintype F]
variable {q : MvPolynomial (InnerVertex T.side m) ℚ}
  {ks : List (InnerVertex T.side m)} {π : Equiv.Perm (InnerVertex T.side m)}

open Classical in
/-- **The row of a vertex inside a face.** -/
theorem tropicalXRun_faceVertex (hm : 0 < m)
    (hε : ∀ a b, mTriangulationExchange T m a b = -mTriangulationExchange T m b a) (hq : q ≠ 0)
    (himage : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K),
      (∀ v, x v ≠ 0) → aeval x q ≠ 0 → ImageAt T T (fun _ _ (L L' : FramedLocalSystem _ m P) =>
        ∃ L₁ L₂, IsRotationImage T L L₁ ∧ IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧
          IsDualSystem L₂ L') K x
        fun v => xMutationRun (mTriangulationExchange T m) ks x (π v))
    (f : F) (a : TripleIndex m) (l : InnerVertex T.side m) :
    tropicalXRun (mTriangulationExchange T m) ks (Pi.single l 1) (π (innerFaceVertex T f a)) =
      -(Pi.single (innerFaceVertex T f a) 1 : InnerVertex T.side m → ℤ) l := by
  refine tropicalXRun_single_eq_of_curves hε ks _ hq
    (J := Finset.univ.filter fun v => ∃ w, v = innerFaceVertex T f w) (fun w hw => ?_) l
  have he : Function.Injective (innerFaceVertex T f : TripleIndex m → _) := fun a b h =>
    (Prod.ext_iff.1 (innerFaceVertex_injective (a₁ := (f, a)) (a₂ := (f, b)) h)).2
  obtain ⟨S, hS, hSw⟩ :=
    exists_triangleDegeneration (fun b => w (innerFaceVertex T f b)) fun b => hw _
  choose Ψ hΨ using fun t i => (existsUnique_isDualFlag (S t (i + 1))).exists
  have hR := (hSw a).2 Ψ (Eventually.of_forall hΨ)
  let r : ℝ → TripleIndex m → ℝ := fun t b => vertexCoordinate (S t) b.1
  refine ⟨fun t => Function.extend (innerFaceVertex T f) (r t) fun j => t ^ (w j : ℤ),
    fun t => vertexCoordinate (Ψ t) a.1, leads_extend he fun b => (hSw b).1, ?_, hR⟩
  filter_upwards [hS, hR.eventually_ne_zero one_ne_zero] with t ht hne
  refine tendsto_run_faceVertex hm himage (fun b => Finset.mem_filter.2 ⟨Finset.mem_univ _, b, rfl⟩)
    (fun k hk b hb hbm => ?_) ht (fun b => ?_) (hΨ t) a (abs_ne_zero.1 hne)
  · simp only [Finset.mem_filter, not_and, not_exists]
    exact fun _ c => (innerFaceVertex_ne_innerSideVertex f c (f, k) hk hb hbm).symm
  · rw [faceValues, he.extend_apply]

open Classical in
/-- **The row of a vertex on an edge.** -/
theorem tropicalXRun_sideVertex (hm : 0 < m) (hinj : ∀ f, Function.Injective (T.side f))
    (hε : ∀ a b, mTriangulationExchange T m a b = -mTriangulationExchange T m b a) (hq : q ≠ 0)
    (himage : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K),
      (∀ v, x v ≠ 0) → aeval x q ≠ 0 → ImageAt T T (fun _ _ (L L' : FramedLocalSystem _ m P) =>
        ∃ L₁ L₂, IsRotationImage T L L₁ ∧ IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧
          IsDualSystem L₂ L') K x
        fun v => xMutationRun (mTriangulationExchange T m) ks x (π v))
    {p p' : F × Fin 3} (hmate : T.IsMate p p') {a : ℕ} (ha : 0 < a) (ham : a < m)
    (l : InnerVertex T.side m) :
    tropicalXRun (mTriangulationExchange T m) ks (Pi.single l 1)
        (π (innerSideVertex T p ⟨p', hmate⟩ ha ham)) =
      -(Pi.single (innerSideVertex T p ⟨p', hmate⟩ ha ham) 1 : InnerVertex T.side m → ℤ) l := by
  obtain ⟨f, k⟩ := p
  obtain ⟨g, k'⟩ := p'
  have hfg : f ≠ g := by
    rintro rfl
    exact hmate.1 (Prod.ext rfl (hinj f hmate.2))
  let S' := {n : ℕ // 0 < n ∧ n < m}
  let e : (TripleIndex m ⊕ TripleIndex m) ⊕ S' → InnerVertex T.side m :=
    Sum.elim (Sum.elim (fun b => innerFaceVertex T f (rotateIndex k b))
      fun b => innerFaceVertex T g (rotateIndex k' b))
      fun n => innerSideVertex T (f, k) ⟨_, hmate⟩ n.2.1 n.2.2
  have he : Function.Injective e := by
    have hface : ∀ (h : F) (j : Fin 3),
        Function.Injective fun b : TripleIndex m => innerFaceVertex T h (rotateIndex j b) :=
      fun h j b c e => rotateIndex_injective j
        (Prod.ext_iff.1 (innerFaceVertex_injective (a₁ := (h, _)) (a₂ := (h, _)) e)).2
    refine ((hface f k).sumElim (hface g k') fun b c e => hfg
      (congrArg Prod.fst (innerFaceVertex_injective (a₁ := (f, _)) (a₂ := (g, _)) e))).sumElim
      (fun n n' e => Subtype.ext (innerSideVertex_injective e)) ?_
    rintro (b | b) n <;> exact innerFaceVertex_ne_innerSideVertex _ _ _ _ n.2.1 n.2.2
  refine tropicalXRun_single_eq_of_curves hε ks _ hq
    (J := Finset.univ.filter fun v => ∃ c, v = e c) (fun w hw => ?_) l
  obtain ⟨Q, hQ, hr, hr', hξ⟩ := exists_quadDegeneration
    (fun b => w (e (.inl (.inl b)))) (fun b => w (e (.inl (.inr b))))
    (fun b => hw _) (fun b => hw _)
    (fun n => if h : 0 < n ∧ n < m then w (e (.inr ⟨n, h⟩)) else 1)
    fun n => by split <;> simp [hw]
  choose Ψ hΨ using fun t i => (existsUnique_isDualFlag (Q t (i + 1))).exists
  let val : ℝ → (TripleIndex m ⊕ TripleIndex m) ⊕ S' → ℝ := fun t =>
    Sum.elim (Sum.elim (fun b : TripleIndex m => vertexCoordinate ![Q t 0, Q t 2, Q t 3] b.1)
      fun b : TripleIndex m => vertexCoordinate ![Q t 2, Q t 0, Q t 1] b.1)
      fun n => edgeCoordinate (Q t) n
  have hval : ∀ c, Leads (fun t => val t c) (w (e c)) 1 := by
    rintro ((b | b) | ⟨n, h1, h2⟩)
    exacts [hr b, hr' b, by simpa [val, dif_pos (And.intro h1 h2)] using (hξ n h1 h2).1]
  have hfin : Finite S' := Finite.of_injective (fun n : S' => (⟨n.1, n.2.2⟩ : Fin m))
    fun _ _ h => Subtype.ext (congrArg Fin.val h)
  have hR : Leads (fun t => |edgeCoordinate (Ψ t) a|) (-(w (e (.inr ⟨a, ha, ham⟩)) : ℤ)) 1 := by
    simpa [dif_pos (And.intro ha ham)] using (hξ a ha ham).2 Ψ (Eventually.of_forall hΨ)
  refine ⟨fun t => Function.extend e (val t) fun j => t ^ (w j : ℤ),
    fun t => edgeCoordinate (Ψ t) a, leads_extend he hval, ?_, hR⟩
  filter_upwards [hQ, eventually_all.2 fun c => (hval c).eventually_pos one_pos,
    hR.eventually_ne_zero one_ne_zero, self_mem_nhdsWithin] with t hQt hpos hne ht
  obtain ⟨hS, hS₁⟩ := hQt
  set x : InnerVertex T.side m → ℝ := Function.extend e (val t) fun j => t ^ (w j : ℤ)
  have hx : ∀ v, 0 < x v := fun v => by
    by_cases hv : ∃ c, e c = v
    · obtain ⟨c, rfl⟩ := hv
      simp only [x, he.extend_apply]
      exact hpos c
    · simp only [x, Function.extend_apply' _ _ _ hv]
      exact zpow_pos ht _
  have hquad : ![Q t 0,
      (crossingElement ![Q t 0, Q t 2, Q t 3] ![Q t 2, Q t 0, Q t 1] (sideValues T x (f, k)))⁻¹ •
        ![Q t 2, Q t 0, Q t 1] 2, Q t 2, Q t 3] = Q t := by
    have h4 : ![Q t 0, Q t 1, Q t 2, Q t 3] = Q t := funext fun i => by fin_cases i <;> rfl
    have h1 : (1 : PGL(m, ℝ)) = crossingElement ![Q t 0, Q t 2, Q t 3] ![Q t 2, Q t 0, Q t 1]
        (sideValues T x (f, k)) := by
      refine (eq_crossingElement hS hS₁ hm (one_smul _ _) (one_smul _ _)).trans ?_
      rw [crossingElement, crossingElement, crossClass_congr fun n h1 h2 => ?_]
      rw [sideValues, dif_pos ⟨h1, h2, (g, k'), hmate⟩]
      refine Eq.trans ?_
        (he.extend_apply (val t) (fun j => t ^ (w j : ℤ)) (.inr ⟨n, h1, h2⟩)).symm
      simp [val, h4]
    rw [← h1]
    simpa using h4
  have hJf : ∀ b, innerFaceVertex T f b ∈ Finset.univ.filter fun v => ∃ c, v = e c := fun b =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (.inl (rotateIndex (-k) b)),
      congrArg (innerFaceVertex T f) (Subtype.ext (funext fun i => by simp [rotateIndex]))⟩
  have hJg : ∀ b, innerFaceVertex T g b ∈ Finset.univ.filter fun v => ∃ c, v = e c := fun b =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (.inr (rotateIndex (-k') b)),
      congrArg (innerFaceVertex T g) (Subtype.ext (funext fun i => by simp [rotateIndex]))⟩
  refine tendsto_run_sideVertex hm hinj himage hx hmate hJf hJg
    (fun n h1 h2 => Finset.mem_filter.2 ⟨Finset.mem_univ _, .inr ⟨n, h1, h2⟩, rfl⟩)
    (fun c hc n h1 h2 hne₁ hne₂ => ?_) hS hS₁ (fun b => ?_) (fun b => ?_)
    (fun i => by
      show IsDualFlag (![Q t 0, _, Q t 2, Q t 3] (i + 1)) _
      rw [hquad]
      exact hΨ t i) ha ham (abs_ne_zero.1 hne)
  · simp only [Finset.mem_filter, not_and, not_exists]
    rintro - ((b | b) | b) h
    · exact innerFaceVertex_ne_innerSideVertex _ _ _ hc h1 h2 h.symm
    · exact innerFaceVertex_ne_innerSideVertex _ _ _ hc h1 h2 h.symm
    · rcases eq_or_isMate_of_innerSideVertex_eq (hq' := ⟨_, hmate⟩) (hb := b.2.1) (hbm := b.2.2) h
        with h' | h'
      · exact hne₁ h'
      · exact hne₂ (h'.symm.unique hmate)
  · rw [faceValues]
    exact (he.extend_apply (val t) (fun j => t ^ (w j : ℤ)) (.inl (.inl b))).symm
  · rw [faceValues]
    exact (he.extend_apply (val t) (fun j => t ^ (w j : ℤ)) (.inl (.inr b))).symm

/-- **A run that gives `* ∘ W₀ ∘ R` is a cluster Donaldson–Thomas transformation.** -/
theorem isClusterDTSequence_of_imageAt (hm : 0 < m)
    (hinj : ∀ f, Function.Injective (T.side f)) (hq : q ≠ 0)
    (himage : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K),
      (∀ v, x v ≠ 0) → aeval x q ≠ 0 → ImageAt T T (fun _ _ (L L' : FramedLocalSystem _ m P) =>
        ∃ L₁ L₂, IsRotationImage T L L₁ ∧ IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧
          IsDualSystem L₂ L') K x
        fun v => xMutationRun (mTriangulationExchange T m) ks x (π v)) :
    IsClusterDTSequence (mTriangulationExchange T m) ks π := by
  refine isClusterDTSequence_of_tropical (mTriangulationExchange_skew T) fun l i => ?_
  have key : tropicalXRun (mTriangulationExchange T m) ks (Pi.single l 1) (π i) =
      -(Pi.single i 1 : InnerVertex T.side m → ℤ) l := by
    rcases exists_innerFaceVertex_or_innerSideVertex i with
      ⟨f, w, rfl⟩ | ⟨p, ⟨p', hp⟩, a, ha, ham, rfl⟩
    · convert tropicalXRun_faceVertex hm (mTriangulationExchange_skew T) hq himage f w l
    · convert tropicalXRun_sideVertex hm hinj (mTriangulationExchange_skew T) hq himage hp ha ham l
  simpa [Pi.single_apply, eq_comm] using key

omit q in
/-- **A run of `* ∘ W₀ ∘ R` gives a cluster Donaldson–Thomas transformation, and every one is that
map.** -/
theorem exists_isClusterDTSequence_of_isSystemRun (hm : 0 < m)
    (hinj : ∀ f, Function.Injective (T.side f))
    (h : IsSystemRun T T fun _ _ (L L' : FramedLocalSystem _ m P) =>
      ∃ L₁ L₂, IsRotationImage T L L₁ ∧ IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧
        IsDualSystem L₂ L') :
    HasClusterDTTransformation (mTriangulationExchange T m) ∧
      ∀ ks π, IsClusterDTSequence (mTriangulationExchange T m) ks π →
        GarsideBaxter.IsBirationallyEqual (Obj := fun K _ => FramedLocalSystem K m P)
          (fun _ _ L L' => L.IsIsomorphic L') (fun _ _ L x => HasInnerCoordinates T L x)
          (fun _ _ L L' => ∃ L₁ L₂, IsRotationImage T L L₁ ∧
            IsWeylImage (fun _ => Fin.revPerm) L₁ L₂ ∧ IsDualSystem L₂ L')
          fun _ _ x i => xMutationRun (mTriangulationExchange T m) ks x (π i) := by
  obtain ⟨ks₀, π₀, -, q, hq, himage⟩ := h
  have hDT := isClusterDTSequence_of_imageAt hm hinj hq himage
  refine ⟨⟨ks₀, π₀, hDT⟩, fun ks π hks => ?_⟩
  obtain ⟨q', hq', heq⟩ :=
    xMutationRun_eq_of_isClusterDTSequence (mTriangulationExchange_skew T) hks hDT
  refine isBirationallyEqual_of_imageAt hm (isBirationalSelfMap_run _ ks π)
    ⟨q * q', mul_ne_zero hq hq', fun K _ _ x hx hqx => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hqx
  rw [funext (heq K x hqx.2)]
  exact himage K x hx hqx.1

end GarsideBaxter.DonaldsonThomas
