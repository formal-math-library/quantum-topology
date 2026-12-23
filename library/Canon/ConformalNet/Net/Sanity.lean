import Canon.ConformalNet.Net
import Canon.ConformalNet.Trivial
import Canon.Lemmas.ConformalNet.Decomposition
import Canon.Lemmas.ConformalNet.SmallNets
import Canon.Lemmas.VonNeumann.NormalHom.Range
import Canon.Lemmas.VonNeumann.UnitalContraction
import Canon.Lemmas.FurtherNotions.FockNet.Operators

/-!
# Tests for nets of von Neumann algebras

* The operators on the Fock spaces of the half-densities on the intervals form a net in which the
  algebra of a proper subinterval is a proper subalgebra.
* All operators on `ℂ²`, with transposition for the embeddings that reverse the orientation, form
  a net; an antimultiplicative map occurs in it, and it is irreducible.
* The diagonal operators form a net that is not irreducible. It is the sum of two trivial nets,
  and not of one; nor is the trivial net a sum of two or of none.
* With the exchange of the entries for reversing embeddings the diagonal operators form a second
  net with the same algebras, which is not a sum of two trivial nets.
* An antiisomorphism relates a net with its opposite.
* Every net contains the numbers, the image of an algebra is a von Neumann algebra, and a reversal
  acts as the identity on commutative algebras only. That maps commute with adjoints follows from
  the other laws.
* The scalars on a space that is not separable form an irreducible net with large commutants.
* A conformal net with finite-dimensional centres is irreducible exactly when it has no direct sum
  decomposition into two nets neither of which is zero; the zero net counts as irreducible.
-/

noncomputable section

namespace ConformalNet.NetTests

open VonNeumannAlgebra VonNeumannAlgebra.Plane SmallNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- In the Fock net the algebra grows with the interval: a proper subinterval has a proper
subalgebra. -/
theorem exists_not_surjective_map : ∃ A : Net, ∀ (I J : Interval) (f : Interval.Emb I J),
    f.range ≠ J.carrier → ¬ Function.Surjective (A.map f) :=
  ⟨FurtherNotions.FockNet.net, fun _ _ => FurtherNotions.FockNet.not_surjective_map⟩

/-- A net can have a map that does not preserve products. -/
theorem exists_map_mul_ne : ∃ (A : Net) (I J : Interval) (f : Interval.Emb I J)
    (x y : (A.alg I).Elements), A.map f (x * y) ≠ A.map f x * A.map f y := by
  let I : Interval := ⟨0, 1, one_pos⟩
  refine ⟨transposeNet, I, I.reverse, I.flip, ⟨first, mem_allOperators _⟩,
    ⟨lift, mem_allOperators _⟩, fun h => ?_⟩
  have hn : ¬ I.flip.IsPreserving := fun hp => by
    have h01 : -(0 : ℝ) < -(1 : ℝ) := hp (Interval.Emb.lo_lt_hi I)
    linarith
  rw [transposeNet.map_mul_rev _ hn] at h
  have h' : transposePower (reverses I.flip) lift * transposePower (reverses I.flip) first =
      transposePower (reverses I.flip) first * transposePower (reverses I.flip) lift :=
    congrArg Subtype.val h
  rw [reverses_eq_true hn] at h'
  have h'' : transpose (first * lift) = transpose (lift * first) := by
    rw [transpose_mul, transpose_mul]
    exact h'
  exact first_mul_lift_ne
    (by rw [← transpose_transpose (first * lift), h'', transpose_transpose])

/-- In every net a reflection undoes itself. -/
theorem map_flip_map_flip (A : Net) (I : Interval) (x : (A.alg I).Elements) :
    A.map ((Interval.Emb.reflect (I := I.reverse) (J := I) 0 (by simp [Interval.reverse])
      (by simp [Interval.reverse]))) (A.map I.flip x) = x := by
  rw [← A.map_comp]
  refine (congrArg (fun e => A.map e x) (Interval.Emb.ext (funext fun p => Subtype.ext ?_))).trans
    (A.map_id I x)
  simp [Interval.Emb.comp, Interval.Emb.reflect, Interval.Emb.ofFun, Interval.flip,
    Interval.Emb.id]

/-- The numbers lie in every net, and all maps fix them. -/
theorem exists_scalars (A : Net) : ∃ ι : ∀ I, ℂ →⋆ₐ[ℂ] (A.alg I).Elements,
    ∀ (I J : Interval) (f : Interval.Emb I J) (c : ℂ), A.map f (ι I c) = ι J c := by
  refine ⟨fun I => StarAlgHom.ofId ℂ _, fun I J f c => ?_⟩
  show A.map f (algebraMap ℂ _ c) = algebraMap ℂ _ c
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact (map_smul (A.map f) c 1).trans (congrArg (c • ·) (A.map_one f))

/-- If a reversal of an interval acts as the identity, the algebra of the interval is
commutative. -/
theorem mul_comm_of_map_eq_self (A : Net) {I : Interval} (r : Interval.Emb I I)
    (hr : ¬ r.IsPreserving) (h : ∀ x, A.map r x = x) (x y : (A.alg I).Elements) :
    x * y = y * x :=
  (h (x * y)).symm.trans ((A.map_mul_rev r hr x y).trans (congrArg₂ (· * ·) (h y) (h x)))

/-- A normal map that preserves the unit commutes with adjoints by itself, because it does not
increase norms. -/
theorem map_star_of_isNormalMap {M N : VonNeumannAlgCat.{0}} (f : M.Elements →ₗ[ℂ] N.Elements)
    (h1 : f 1 = 1) (hf : IsNormalMap fun x => ((f x : N.Elements) : N.space →L[ℂ] N.space))
    (x : M.Elements) : f (star x) = star (f x) :=
  Subtype.ext <| map_star_of_norm_le (M := M.alg)
    (N.alg.toStarSubalgebra.subtype.toAlgHom.toLinearMap ∘ₗ f) (congrArg Subtype.val h1) hf.1 x

/-- **The image of an algebra is a von Neumann algebra**, because the maps are normal. -/
theorem exists_coe_eq_range (A : Net) {I J : Interval} (f : Interval.Emb I J) :
    ∃ N : VonNeumannAlgebra (A.alg J).space, ∀ y, y ∈ N ↔ ∃ x, (A.map f x).1 = y := by
  have key {I : Interval} (f : Interval.Emb I J) (hf : f.IsPreserving) :
      ∃ N : VonNeumannAlgebra (A.alg J).space, ∀ y, y ∈ N ↔ ∃ x, (A.map f x).1 = y := by
    let φ : NormalStarAlgHom (A.alg I).alg (A.alg J).alg :=
      ⟨{ toFun := A.map f
         map_one' := A.map_one f
         map_mul' := A.map_mul f hf
         map_zero' := map_zero (A.map f)
         map_add' := map_add (A.map f)
         commutes' := fun c => by
           rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
           exact (map_smul (A.map f) c 1).trans (congrArg (c • ·) (A.map_one f))
         map_star' := A.map_star f }, A.map_normal f⟩
    exact ⟨IsNormalMap.range φ.rep φ.isNormalMap_rep, fun _ => Iff.rfl⟩
  by_cases hf : f.IsPreserving
  · exact key f hf
  · let g : Interval.Emb I.reverse I := Interval.Emb.reflect 0 (by simp [Interval.reverse])
      (by simp [Interval.reverse])
    obtain ⟨N, hN⟩ := key (f.comp g) ((Interval.Emb.isPreserving_comp f g).2
      (iff_of_false hf (Interval.Emb.not_isPreserving_reflect _ _ _)))
    refine ⟨N, fun y => (hN y).trans ⟨fun ⟨z, hz⟩ => ⟨A.map g z, ?_⟩, fun ⟨x, hx⟩ =>
      ⟨A.map I.flip x, ?_⟩⟩⟩
    · rw [← A.map_comp, hz]
    · rw [A.map_comp, map_flip_map_flip, hx]

/-- An element whose image is a multiple of the unit is that multiple. -/
theorem eq_smul_one_of_map (A : Net) {I J : Interval} (f : Interval.Emb I J)
    (x : (A.alg I).Elements) (c : ℂ) (h : A.map f x = c • 1) : x = c • 1 :=
  A.map_injective f (by rw [h, map_smul, A.map_one])

/-- All operators on `ℂ²` form an irreducible net. -/
theorem isIrreducible_transposeNet : transposeNet.IsIrreducible := fun _ =>
  ⟨Set.ext fun x => by
    refine ⟨fun ⟨_, hc⟩ => ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_commute_rankOne (H := Space) x fun u v =>
        mem_commutant_iff.1 hc _ (mem_allOperators (InnerProductSpace.rankOne ℂ u v))
      exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
    · rintro ⟨c, rfl⟩
      exact ⟨mem_allOperators _, mem_commutant_iff.2 fun g _ => (Algebra.commutes c g).symm⟩⟩

/-- The trivial net is irreducible. -/
theorem isIrreducible_trivial : Net.trivial.IsIrreducible := fun _ => by
  have hm : ∀ (k : ℂ →L[ℂ] ℂ) (w : ℂ), k w = w * k 1 := fun k w => by
    simpa using k.map_smul w 1
  have hc : ∀ g z : ℂ →L[ℂ] ℂ, g * z = z * g := fun g z => ContinuousLinearMap.ext fun w => by
    show g (z w) = z (g w)
    rw [hm g (z w), hm z (g w), hm z w, hm g w]
    ring
  refine ⟨Set.ext fun (z : ℂ →L[ℂ] ℂ) => ⟨fun _ => ⟨z 1, ?_⟩, fun _ => ?_⟩⟩
  · have hz : algebraMap ℂ (ℂ →L[ℂ] ℂ) (z 1) = z := ContinuousLinearMap.ext fun w => by
      show z 1 * w = z w
      rw [hm z w, mul_comm]
    exact hz
  · exact ⟨Set.mem_univ z, mem_commutant_iff.2 fun (g : ℂ →L[ℂ] ℂ) _ => hc g z⟩

/-- The scalars on a space that is not separable form an irreducible net: what counts is the
centre, not the commutant, which consists of all operators here. -/
theorem isIrreducible_wideNet : wideNet.IsIrreducible := fun _ => by
  refine ⟨Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := mem_scalarOperators.1 hx.1
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc.symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(scalarOperators _).toStarSubalgebra.algebraMap_mem c,
      mem_commutant_iff.2 fun g _ => (Algebra.commutes c g).symm⟩

/-- The diagonal operators do not form an irreducible net. -/
theorem not_isIrreducible_twoPointNet : ¬ twoPointNet.IsIrreducible := fun h => by
  have hz : first ∈ (diag : Set (Space →L[ℂ] Space)) ∩ diag.commutant :=
    ⟨first_mem_diag, mem_commutant_iff.2 fun g hg =>
      congrArg Subtype.val (diag_mul_comm ⟨g, hg⟩ ⟨first, first_mem_diag⟩)⟩
  obtain ⟨c, hc⟩ := (Set.ext_iff.1 (h ⟨0, 1, one_pos⟩).inter_commutant first).1 hz
  change algebraMap ℂ (Space →L[ℂ] Space) c = first at hc
  rw [Algebra.algebraMap_eq_smul_one] at hc
  have h0 := congrFun (congrFun (congrArg mat hc) 0) 0
  have h1 := congrFun (congrFun (congrArg mat hc) 1) 1
  simp [mat_smul, first] at h0 h1
  rw [h1] at h0
  exact zero_ne_one h0

/-- **A conformal net is irreducible exactly when it has no non-trivial direct sum decomposition**:
of two nets whose sum it is, one is zero on all intervals. -/
theorem isIrreducible_iff_forall_isDirectSum {A : Net} (hA : A.IsConformal)
    (hf : ∀ I, FiniteDimensional ℂ (centreAlgebra (A.alg I).alg).toStarSubalgebra) :
    A.IsIrreducible ↔ ∀ B : Fin 2 → Net, A.IsDirectSum B →
      ∃ i, ∀ I, Subsingleton ((B i).alg I).Elements := by
  constructor
  · rintro h B ⟨π, -, hb⟩
    let I₀ : Interval := ⟨0, 1, one_pos⟩
    suffices hs : ∃ i, (1 : ((B i).alg I₀).Elements) = 0 by
      obtain ⟨i, hi⟩ := hs
      have : Subsingleton ((B i).alg I₀).Elements :=
        ⟨fun x y => by rw [← mul_one x, ← mul_one y, hi, mul_zero, mul_zero]⟩
      exact ⟨i, fun I => ((B i).map_injective (Interval.affine I I₀)).subsingleton⟩
    obtain ⟨x, hx⟩ := (hb I₀).2 (Pi.single 0 1)
    obtain ⟨c, hc⟩ := (inter_commutant_eq_range_algebraMap_iff _).1 (h I₀).inter_commutant x x.2
      (mem_commutant_iff.2 fun g hg => by
        refine congrArg Subtype.val ((hb I₀).1 (funext fun i => ?_) :
          (⟨g, hg⟩ : (A.alg I₀).Elements) * x = x * ⟨g, hg⟩)
        show π i I₀ _ = π i I₀ _
        rw [_root_.map_mul, _root_.map_mul, show π i I₀ x = _ from congrFun hx i]
        fin_cases i <;> simp)
    have hc' : ∀ i, π i I₀ x = c • 1 := fun i => by
      rw [show x = c • 1 from Subtype.ext hc]
      exact (map_smul (π i I₀) c 1).trans (congrArg (c • ·) (map_one (π i I₀)))
    have h₀ : (1 : ((B 0).alg I₀).Elements) = c • 1 := (congrFun hx 0).symm.trans (hc' 0)
    have h₁ : (0 : ((B 1).alg I₀).Elements) = c • 1 := (congrFun hx 1).symm.trans (hc' 1)
    by_cases hc0 : c = 0
    · exact ⟨0, by rw [h₀, hc0, zero_smul]⟩
    · exact ⟨1, (smul_eq_zero_iff_right hc0).1 h₁.symm⟩
  · intro h I
    refine ⟨(inter_commutant_eq_range_algebraMap_iff _).2 fun z hz hz' => ?_⟩
    suffices hmin : ∀ g ∈ centreAlgebra (A.alg I).alg, IsStarProjection g →
        1 * g = g → g = 0 ∨ g = 1 by
      obtain ⟨c, hc⟩ := exists_smul_eq_of_minimalProjection (centreAlgebra (A.alg I).alg)
        (.one _) (one_mem _) hmin ((mem_centreAlgebra _).2 ⟨hz, hz'⟩)
      exact ⟨c, by rwa [one_mul, mul_one] at hc⟩
    intro g hg hp _
    let e : (A.alg I).Elements := ⟨g, ((mem_centreAlgebra _).1 hg).1⟩
    have he : IsStarProjection e :=
      ⟨Subtype.ext hp.isIdempotentElem.eq, Subtype.ext hp.isSelfAdjoint.star_eq⟩
    have hc : ∀ x, Commute e x := fun x => A.commute_of_mem_centreAlgebra hg x
    let P (p : (A.alg I).Elements) (hp : IsStarProjection p) (hc : ∀ x, Commute p x) :
        Net.CentralFamily A :=
      { proj := fun J => A.map (Interval.affine I J) p
        commute := fun J => A.commute_map_affine hc
        isStarProjection := fun J => A.isStarProjection_map _ hp
        map_proj := fun f => hA.map_map_affine f hc }
    let Q : Fin 2 → Net.CentralFamily A :=
      ![P e he hc, P (1 - e) he.one_sub fun x => (Commute.one_left x).sub_left (hc x)]
    have hQ : A.IsDirectSum fun i => (Q i).summand := by
      refine Net.isDirectSum_summand Q (fun i j hij J => ?_) fun J => ?_
      · have h₀ : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.isIdempotentElem.eq, sub_self]
        have h₁ : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he.isIdempotentElem.eq, sub_self]
        have hp := Interval.isPreserving_affine I J
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact (A.map_mul _ hp e (1 - e)).symm.trans ((congrArg _ h₀).trans (map_zero _))
        · exact (A.map_mul _ hp (1 - e) e).symm.trans ((congrArg _ h₁).trans (map_zero _))
        · exact absurd rfl hij
      · rw [Fin.sum_univ_two]
        show A.map _ e + A.map _ (1 - e) = 1
        rw [← map_add, add_sub_cancel, A.map_one]
    obtain ⟨i, hi⟩ := h _ hQ
    have h0 : (Q i).proj I = 0 := by
      have : Subsingleton ((Q i).summandAlg I).Elements := hi I
      rw [← one_mul ((Q i).proj I), ← (Q i).extend_projection,
        Subsingleton.elim ((Q i).projection I 1) 0, map_zero]
    have h1 : ∀ p : (A.alg I).Elements, A.map (Interval.affine I I) p = p := fun p => by
      rw [Interval.affine_self, A.map_id]
    fin_cases i
    · exact .inl (congrArg Subtype.val ((h1 e).symm.trans h0))
    · exact .inr (congrArg Subtype.val (sub_eq_zero.1 ((h1 (1 - e)).symm.trans h0)).symm)

/-- The numbers as scalar operators. -/
def ofScalar : ℂ →⋆ₐ[ℂ] scalarAlgebra.Elements where
  toFun c := c • 1
  map_one' := one_smul _ _
  map_mul' a b := by rw [smul_mul_smul_comm, one_mul]
  map_zero' := zero_smul _ _
  map_add' a b := add_smul a b 1
  commutes' c := (Algebra.algebraMap_eq_smul_one c).symm
  map_star' c := by rw [star_smul, star_one]

/-- The value of a scalar operator at `1`. -/
def value (x : scalarAlgebra.Elements) : ℂ :=
  let k : ℂ →L[ℂ] ℂ := x.1
  k 1

/-- A scalar is the multiple of the unit by its value. -/
theorem smul_value (x : scalarAlgebra.Elements) : value x • (1 : scalarAlgebra.Elements) = x := by
  refine Subtype.ext ?_
  let k : ℂ →L[ℂ] ℂ := x.1
  show (k 1 • (1 : ℂ →L[ℂ] ℂ)) = k
  exact ContinuousLinearMap.ext_ring (by simp)

/-- Scalars are numbers. -/
theorem bijective_ofScalar : Function.Bijective ofScalar := by
  refine ⟨fun a b h => ?_, fun x => ⟨_, smul_value x⟩⟩
  have h' : (a • (1 : ℂ →L[ℂ] ℂ)) = b • 1 := congrArg Subtype.val h
  simpa using congrArg (fun k : ℂ →L[ℂ] ℂ => k 1) h'

/-- The diagonal operators with identity maps are the sum of two trivial nets. -/
theorem isDirectSum_twoPointNet : twoPointNet.IsDirectSum ![Net.trivial, Net.trivial] := by
  have key : twoPointNet.IsDirectSum fun _ : Fin 2 => Net.trivial := by
    refine ⟨fun i _ => ofScalar.comp (entry i), fun i _ _ _ _ => rfl, fun _ => ?_⟩
    exact (Function.Bijective.piMap (f := fun _ : Fin 2 => ⇑ofScalar)
      fun _ => bijective_ofScalar).comp bijective_entry
  convert key using 1
  exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- A net is the sum of itself alone. -/
theorem isDirectSum_self (A : Net) : A.IsDirectSum ![A] := by
  have key : A.IsDirectSum fun _ : Fin 1 => A :=
    ⟨fun _ _ => StarAlgHom.id ℂ _, fun _ _ _ _ _ => rfl,
      fun _ => ⟨fun _ _ h => congrFun h 0, fun c => ⟨c 0, funext fun i => by
        rw [Subsingleton.elim i 0]; rfl⟩⟩⟩
  convert key using 1
  exact funext fun i => by fin_cases i; rfl

/-- **A sum of commutative algebras is commutative**, because the projections preserve products. -/
theorem mul_comm_of_isDirectSum {C : Net} {n : ℕ} {A : Fin n → Net} (h : C.IsDirectSum A)
    (I : Interval) (hA : ∀ i (x y : ((A i).alg I).Elements), x * y = y * x)
    (x y : (C.alg I).Elements) : x * y = y * x := by
  obtain ⟨π, -, hb⟩ := h
  exact (hb I).1 (funext fun i => (map_mul (π i I) x y).trans
    ((hA i _ _).trans (map_mul (π i I) y x).symm))

/-- The trivial net is not the sum of two copies of itself. -/
theorem not_isDirectSum_trivial_two :
    ¬ Net.trivial.IsDirectSum (fun _ : Fin 2 => Net.trivial) := by
  rintro ⟨π, _, hb⟩
  obtain ⟨x, hx⟩ := (hb ⟨0, 1, one_pos⟩).2 fun i => ofScalar (if i = 0 then 1 else 0)
  have hπ : ∀ i, π i ⟨0, 1, one_pos⟩ x = ofScalar (value x) := fun i => by
    conv_lhs => rw [← smul_value x]
    exact (map_smul _ _ _).trans (congrArg _ (map_one _))
  exact one_ne_zero (bijective_ofScalar.1
    ((congrFun hx 0).symm.trans ((hπ 0).trans ((hπ 1).symm.trans (congrFun hx 1)))))

/-- The diagonal operators are not a single trivial net. -/
theorem not_isDirectSum_twoPointNet_one :
    ¬ twoPointNet.IsDirectSum (fun _ : Fin 1 => Net.trivial) := by
  rintro ⟨π, _, hb⟩
  let I : Interval := ⟨0, 1, one_pos⟩
  let x : (twoPointNet.alg I).Elements := ⟨first, first_mem_diag⟩
  obtain ⟨c, hc⟩ := bijective_ofScalar.2 (π 0 I x)
  have hx : x = c • 1 := (hb I).1 <| funext fun i => by
    rw [Subsingleton.elim i 0]
    show π 0 I x = π 0 I (c • 1)
    rw [map_smul, map_one, ← hc]
    rfl
  have hv : first = c • (1 : Space →L[ℂ] Space) := congrArg Subtype.val hx
  have h0 := congrFun (congrFun (congrArg mat hv) 0) 0
  have h1 := congrFun (congrFun (congrArg mat hv) 1) 1
  simp [first, mat_smul] at h0 h1
  rw [← h1] at h0
  exact one_ne_zero h0

/-- The trivial net is not an empty sum. -/
theorem not_isDirectSum_trivial_none (A : Fin 0 → Net) : ¬ Net.trivial.IsDirectSum A := by
  rintro ⟨π, _, hb⟩
  exact one_ne_zero (bijective_ofScalar.1 ((hb ⟨0, 1, one_pos⟩).1
    (funext fun i => Fin.elim0 i) : ofScalar 1 = ofScalar 0))

/-- Equal algebras do not make nets isomorphic: the exchange obstructs the splitting. -/
theorem not_isDirectSum_exchangeNet :
    ¬ exchangeNet.IsDirectSum (fun _ : Fin 2 => Net.trivial) := by
  rintro ⟨π, hπ, hb⟩
  let I : Interval := ⟨0, 1, one_pos⟩
  let r : Interval.Emb I I := Interval.Emb.reflect 1 (by norm_num [I]) (by norm_num [I])
  have hr : exchangeNet.map r ⟨first, first_mem_diag⟩ = ⟨first, first_mem_diag⟩ :=
    (hb I).1 (funext fun i => hπ i r _)
  have hn : ¬ r.IsPreserving := Interval.Emb.not_isPreserving_reflect _ _ _
  apply swap_first_ne
  have this : power (reverses r) first = first := congrArg Subtype.val hr
  rwa [reverses_eq_true hn] at this

/-- The opposite net takes its maps from the reversed intervals. -/
theorem reverse_placedNet_map (x) :
    placedNet.reverse.map (Interval.Emb.shift (I := ⟨0, 1, one_pos⟩) (J := ⟨2, 3, by norm_num⟩) 2
      (by norm_num) (by norm_num)) x = x := by
  refine Subtype.ext ?_
  show power (xor (decide ((1 : ℝ) < -0)) (decide ((1 : ℝ) < -2))) x.1 = x.1
  norm_num [power]
  rfl

/-- The algebra of the opposite net is antiisomorphic to the algebra of the net, naturally in
embeddings. -/
theorem exists_antiIso_reverse (A : Net) :
    ∃ θ : ∀ I, (A.alg I).Elements → (A.reverse.alg I).Elements,
      (∀ I, Function.Bijective (θ I)) ∧ (∀ I x y, θ I (x * y) = θ I y * θ I x) ∧
        ∀ I J (f : Interval.Emb I J) x, θ J (A.map f x) = A.reverse.map f (θ I x) := by
  have hn : ∀ I : Interval, ¬ I.flip.IsPreserving := fun I hp => by
    have h : -I.lo < -I.hi := hp (Interval.Emb.lo_lt_hi I)
    linarith [I.lt]
  refine ⟨fun I => A.map I.flip, fun I => ⟨A.map_injective _, fun y => ?_⟩,
    fun I => A.map_mul_rev _ (hn I), fun I J f x => ?_⟩
  · let g : Interval.Emb I.reverse I := Interval.Emb.reflect 0 (by simp [Interval.reverse])
      (by simp [Interval.reverse])
    refine ⟨A.map g y, (A.map_comp I.flip g y).symm.trans ?_⟩
    refine (congrArg (fun e => A.map e y) (Interval.Emb.ext (funext fun p => Subtype.ext ?_))).trans
      (A.map_id I.reverse y)
    simp [g, Interval.Emb.comp, Interval.Emb.reflect, Interval.Emb.ofFun, Interval.flip,
      Interval.Emb.id]
  · show A.map J.flip (A.map f x) = A.map f.reverse (A.map I.flip x)
    rw [← A.map_comp, ← A.map_comp]
    refine congrArg (fun e => A.map e x) (Interval.Emb.ext (funext fun p => Subtype.ext ?_))
    simp [Interval.Emb.comp, Interval.Emb.reverse, Interval.flip]

/-- The opposite of the trivial net is irreducible. -/
theorem isIrreducible_reverse_trivial : Net.trivial.reverse.IsIrreducible :=
  fun I => isIrreducible_trivial I.reverse

end ConformalNet.NetTests

end
