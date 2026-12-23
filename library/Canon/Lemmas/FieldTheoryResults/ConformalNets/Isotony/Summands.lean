/-
Every defect has injective maps over summands of its nets.
-/
import Canon.Lemmas.ConformalNet.DefectCentre
import Canon.Lemmas.ConformalNet.Dual.Exchanged
import Canon.Lemmas.ConformalNet.Summand
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteNet
import Canon.Lemmas.FurtherNotions.ConformalNets.WhiteKernel
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Basic
import Canon.Lemmas.VonNeumann.NormalHom.Kernel

/-!
# Defects over summands of their nets

The maps of white and of black intervals in a defect may have kernels. Between finite conformal nets
these kernels are the complements of summands of the two nets, the same for all intervals. So every
defect is a fully isotonic defect between summands of its nets, and the other summands act as zero.
Between irreducible nets only the zero defect is not fully isotonic.

## Main definitions

* `ConformalNet.BicolouredNet.toSummands`: a defect read between summands of its nets.

## Main results

* `ConformalNet.BicolouredNet.exists_centralFamily_white`,
  `ConformalNet.BicolouredNet.exists_centralFamily_black`: the kernels.
* `FieldTheoryResults.ConformalNets.Defect.exists_isFullyIsotonic_toSummands`: every defect is fully isotonic
  over summands.
* `ConformalNet.BicolouredNet.isFullyIsotonic_iff_nontrivial`: defects between irreducible nets.
-/

open Set VonNeumannAlgebra
open ConformalNet.BiInterval

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BicolouredNet

variable {A B : Net} (D : BicolouredNet A B) {I J : BiInterval} {K L : Interval}

/-- A natural family of elements acts alike through all white intervals of a bicoloured one. -/
theorem white_eq_white {c : ∀ K, (A.alg K).Elements}
    (hc : ∀ {K L : Interval} (f : Interval.Emb K L), A.map f (c K) = c L) (g : WhiteEmb K I)
    (g' : WhiteEmb L I) : D.white g (c K) = D.white g' (c L) := by
  obtain ⟨a, b, ha, hab, hb, hr⟩ := g.toEmb.range_eq_Icc
  obtain ⟨a', b', ha', hab', hb', hr'⟩ := g'.toEmb.range_eq_Icc
  have hneg : ∀ {K : Interval} (g : WhiteEmb K I), ∀ t ∈ g.toEmb.range, t < 0 := fun g => by
    rintro _ ⟨x, rfl⟩
    exact g.neg x
  have hm : max b b' < 0 := max_lt (hneg g b (hr ▸ right_mem_Icc.2 hab.le))
    (hneg g' b' (hr' ▸ right_mem_Icc.2 hab'.le))
  let M : Interval := ⟨I.lo, max b b', (ha.trans_lt hab).trans_le (le_max_left _ _)⟩
  have key : ∀ {K : Interval} (g : WhiteEmb K I), g.toEmb.range ⊆ M.carrier →
      D.white g (c K) = D.white (WhiteEmb.incl (J := M) (le_refl I.lo) hm) (c M) := fun g h => by
    rw [← hc (g.toEmb.corestrict M h), ← D.white_comp]
    rfl
  rw [key g (hr ▸ Icc_subset_Icc ha (le_max_left _ _)),
    key g' (hr' ▸ Icc_subset_Icc ha' (le_max_right _ _))]

/-- The kernel of the map of a white interval is cut out by a central projection. -/
theorem exists_white_eq_zero_iff (g : WhiteEmb K I) :
    ∃ z : (A.alg K).Elements, IsStarProjection z ∧ (∀ x, Commute x z) ∧
      ∀ x, D.white g x = 0 ↔ x * z = 0 := by
  have key : ∀ {I : BiInterval} (g : WhiteEmb K I), g.IsPreserving →
      ∃ z : (A.alg K).Elements, IsStarProjection z ∧ (∀ x, Commute x z) ∧
        ∀ x, D.white g x = 0 ↔ x * z = 0 := fun {I} g hg => by
    let φ := (D.white_oriented g).toNormalStarAlgHom hg
    obtain ⟨z, hz, hc, -, h, -⟩ := IsNormalMap.exists_central_projection_ker
      ((D.alg I).alg.toStarSubalgebra.subtype.comp φ.toStarAlgHom) φ.isNormal
    exact ⟨z, hz, hc, fun x => (Subtype.ext_iff (a1 := D.white g x) (a2 := 0)).trans (h x)⟩
  by_cases hg : g.IsPreserving
  · exact key g hg
  obtain ⟨z, hz, hc, h⟩ := key (I.flip.compWhite g) (by
    unfold WhiteEmb.IsPreserving at hg ⊢
    show g.toEmb.IsPreserving ↔ (!I.positive) = true
    cases h : I.positive <;> simp_all)
  refine ⟨z, hz, hc, fun x => Iff.trans ?_ (h x)⟩
  rw [D.map_white]
  exact (map_eq_zero_iff _ (D.map_injective I.flip)).symm

/-- A natural family of elements acts as zero on all white intervals or on none. -/
theorem white_eq_zero_iff {c : ∀ K, (A.alg K).Elements}
    (hc : ∀ {K L : Interval} (f : Interval.Emb K L), A.map f (c K) = c L) (g : WhiteEmb K I)
    (g' : WhiteEmb L J) : D.white g (c K) = 0 ↔ D.white g' (c L) = 0 := by
  obtain ⟨f⟩ := Emb.nonempty I J
  rw [← D.white_eq_white hc (f.compWhite g) g', D.map_white,
    map_eq_zero_iff _ (D.map_injective f)]

/-- **The maps of white intervals are injective on a summand of the net and zero on the rest.** -/
theorem exists_centralFamily_white (hA : A.IsConformal)
    (hf : ∀ K, FiniteDimensional ℂ (centreAlgebra (A.alg K).alg).toStarSubalgebra) :
    ∃ P : Net.CentralFamily A, ∀ {K : Interval} {I : BiInterval} (g : WhiteEmb K I) x,
      D.white g x = 0 ↔ x * P.proj K = 0 := by
  have ex : ∀ {K : Interval} {I : BiInterval} (g : WhiteEmb K I), ∃ P : Net.CentralFamily A,
      ∀ x, D.white g x = 0 ↔ x * P.proj K = 0 := fun {K I} g => by
    obtain ⟨z, hz, hc, h⟩ := D.exists_white_eq_zero_iff g
    have hc' : ∀ x, Commute z x := fun x => (hc x).symm
    refine ⟨⟨fun L => A.map (Interval.affine K L) z, fun L => A.commute_map_affine hc',
      fun L => A.isStarProjection_map _ hz, fun f => hA.map_map_affine f hc'⟩, ?_⟩
    show ∀ x, _ ↔ x * A.map (Interval.affine K K) z = 0
    rwa [hA.map_eq_self_of_isPreserving (Interval.isPreserving_affine K K) hc']
  have le : ∀ {K L : Interval} {I J : BiInterval} (g : WhiteEmb K I) (g' : WhiteEmb L J)
      {P Q : Net.CentralFamily A}, (∀ x, D.white g x = 0 ↔ x * P.proj K = 0) →
        (∀ x, D.white g' x = 0 ↔ x * Q.proj L = 0) →
          ∀ M, Q.proj M = P.proj M * Q.proj M := fun {K L I J} g g' {P Q} hP hQ M => by
    have hc : ∀ {K L : Interval} (f : Interval.Emb K L), A.map f (1 - P.proj K) = 1 - P.proj L :=
      fun f => by rw [map_sub, A.map_one, P.map_proj]
    have h := (hQ _).1 ((D.white_eq_zero_iff hc g g').1 ((hP _).2 (by
      rw [sub_mul, one_mul, (P.isStarProjection K).isIdempotentElem.eq, sub_self])))
    have h' := congrArg (A.map (Interval.affine L M)) h
    rw [Q.map_mul_proj, hc, map_zero, sub_mul, one_mul] at h'
    exact sub_eq_zero.1 h'
  let g₀ : WhiteEmb ⟨-1, -1 / 2, by norm_num⟩ standard := .incl le_rfl (by norm_num)
  obtain ⟨P, hP⟩ := ex g₀
  refine ⟨P, fun {K I} g x => ?_⟩
  obtain ⟨Q, hQ⟩ := ex g
  rw [hQ, le g₀ g hP hQ K, (P.commute K _).eq, ← le g g₀ hQ hP K]

/-- **The maps of black intervals are injective on a summand of the net and zero on the rest.** -/
theorem exists_centralFamily_black (hB : B.IsConformal)
    (hf : ∀ K, FiniteDimensional ℂ (centreAlgebra (B.alg K).alg).toStarSubalgebra) :
    ∃ Q : Net.CentralFamily B, ∀ {K : Interval} {I : BiInterval} (g : BlackEmb K I) y,
      D.black g y = 0 ↔ y * Q.proj K = 0 := by
  obtain ⟨Q, hQ⟩ := D.exchanged.exists_centralFamily_white hB hf
  refine ⟨Q, fun {K I} g y => Iff.trans ?_ (hQ g.exchanged y)⟩
  let f : Emb I I.exchanged.exchanged := .incl (neg_neg _).le (neg_neg _).ge
  have hg : f.compBlack g = g.exchanged.exchanged :=
    BlackEmb.ext (funext fun _ => Subtype.ext (neg_neg _).symm)
  rw [← map_eq_zero_iff _ (D.map_injective f), ← D.map_black, hg]
  rfl

end BicolouredNet

namespace Net.CentralFamily

variable {A : Net} (P : CentralFamily A) {J K L : Interval}

/-- The extension by zero is natural. -/
theorem extend_summand_map (f : Interval.Emb K L) (y : (P.summand.alg K).Elements) :
    P.extend L (P.summand.map f y) = A.map f (P.extend K y) := by
  obtain ⟨x, rfl⟩ := P.projection_surjective K y
  rw [P.summand_map_projection, P.extend_projection, P.extend_projection, P.map_mul_proj]

/-- The extension of the identity is the projection. -/
theorem extend_one (K : Interval) : P.extend K 1 = P.proj K := by
  rw [← P.projection_proj, P.extend_projection, (P.isStarProjection K).isIdempotentElem.eq]

/-- A homomorphism or antihomomorphism that is one on the projection, restricted to the summand. -/
theorem isOrientedHom_comp_extend {N : VonNeumannAlgCat.{0}} {p : Prop}
    {φ : (A.alg K).Elements →ₗ[ℂ] N.Elements} (h : IsOrientedHom p φ) (h1 : φ (P.proj K) = 1) :
    IsOrientedHom (M := P.summand.alg K) p (φ ∘ₗ P.extend K) where
  map_one := (congrArg φ (P.extend_one K)).trans h1
  map_star x := (congrArg φ (cornerExtend_star _ _ x)).trans (h.map_star _)
  map_mul hp x y := (congrArg φ (cornerExtend_map_mul _ _ x y)).trans (h.map_mul hp _ _)
  map_mul_rev hp x y := (congrArg φ (cornerExtend_map_mul _ _ x y)).trans (h.map_mul_rev hp _ _)
  normal := h.normal.comp_map
    (isNormalMap_cornerExtend (P.proj_mem_centreAlgebra K) (P.isStarProjection_coe K))

/-- The vacuum sector axiom passes to a summand that acts as the whole net. -/
theorem extendsToDouble_extend {M : VonNeumannAlgCat.{0}}
    {j : (A.alg J).Elements → M.Elements} {σ τ : Interval.Emb J K}
    (h : A.ExtendsToDouble M j σ τ) (h1 : j (P.proj J) = 1) :
    P.summand.ExtendsToDouble M (fun y => j (P.extend J y)) σ τ := by
  obtain ⟨S, Φ, hΦ, hσ, hτ⟩ := h
  have hone : Φ (P.extend K 1) = 1 := by
    rw [P.extend_one, ← P.map_proj σ, hσ, h1, _root_.map_one]
  refine ⟨S, compExtend Φ (P.extend K) (map_add _) (map_smul _) (cornerExtend_map_mul _ _)
    (cornerExtend_star _ _) hone, hΦ.comp_map (isNormalMap_cornerExtend
      (P.proj_mem_centreAlgebra K) (P.isStarProjection_coe K)), fun x => ?_, fun x => ?_⟩
  · exact (congrArg Φ (P.extend_summand_map σ x)).trans (hσ _)
  · exact (congrArg Φ (P.extend_summand_map τ x)).trans (hτ _)

end Net.CentralFamily

namespace BicolouredNet

variable {A B : Net} (D : BicolouredNet A B) (P : Net.CentralFamily A) (Q : Net.CentralFamily B)
  (hP : ∀ {K : Interval} {I : BiInterval} (g : WhiteEmb K I), D.white g (P.proj K) = 1)
  (hQ : ∀ {K : Interval} {I : BiInterval} (g : BlackEmb K I), D.black g (Q.proj K) = 1)

/-- A functor on bicoloured intervals on which the two nets act through summands, as one between
the summands. -/
def toSummands : BicolouredNet P.summand Q.summand where
  alg := D.alg
  map := D.map
  white {K _} g := D.white g ∘ₗ P.extend K
  black {K _} g := D.black g ∘ₗ Q.extend K
  map_oriented := D.map_oriented
  white_oriented g := P.isOrientedHom_comp_extend (D.white_oriented g) (hP g)
  black_oriented g := Q.isOrientedHom_comp_extend (D.black_oriented g) (hQ g)
  map_injective := D.map_injective
  map_id := D.map_id
  map_comp := D.map_comp
  white_comp g f x := (D.white_comp g f _).trans
    (congrArg (D.white g) (P.extend_summand_map f x).symm)
  black_comp g f x := (D.black_comp g f _).trans
    (congrArg (D.black g) (Q.extend_summand_map f x).symm)
  map_white f g _ := D.map_white f g _
  map_black f g _ := D.map_black f g _

variable {D P Q hP hQ}

/-- The net acts through the projection onto the summand. -/
theorem toSummands_white_projection {K : Interval} {I : BiInterval} (g : WhiteEmb K I)
    (x : (A.alg K).Elements) :
    (D.toSummands P Q hP hQ).white g (P.projection K x) = D.white g x := by
  refine (congrArg (D.white g) (P.extend_projection x)).trans ?_
  by_cases hg : g.IsPreserving
  · rw [(D.white_oriented g).map_mul hg, hP, mul_one]
  · rw [(D.white_oriented g).map_mul_rev hg, hP, one_mul]

/-- The net acts through the projection onto the summand. -/
theorem toSummands_black_projection {K : Interval} {I : BiInterval} (g : BlackEmb K I)
    (y : (B.alg K).Elements) :
    (D.toSummands P Q hP hQ).black g (Q.projection K y) = D.black g y := by
  refine (congrArg (D.black g) (Q.extend_projection y)).trans ?_
  by_cases hg : g.IsPreserving
  · rw [(D.black_oriented g).map_mul hg, hQ, mul_one]
  · rw [(D.black_oriented g).map_mul_rev hg, hQ, one_mul]

/-- **It is a defect** if the given functor is one. -/
theorem IsDefect.toSummands (hD : D.IsDefect) : (D.toSummands P Q hP hQ).IsDefect where
  locality_white f g hd x _ := hD.locality_white f g hd x _
  locality_black f g hd x _ := hD.locality_black f g hd x _
  locality_white_white f g hd _ _ := hD.locality_white_white f g hd _ _
  locality_black_black f g hd _ _ := hD.locality_black_black f g hd _ _
  locality_white_black f g _ _ := hD.locality_white_black f g _ _
  additivity := hD.additivity
  additivity_white {_ _ L} f g hc := by
    have h : range (fun x => ((D.toSummands P Q hP hQ).white g x).1) =
        range fun x => (D.white g x).1 :=
      ((P.projection_surjective L).range_comp _).symm.trans (congrArg range
        (funext fun x => congrArg Subtype.val (toSummands_white_projection g x)))
    rw [h]
    exact hD.additivity_white f g hc
  additivity_black {_ _ L} f g hc := by
    have h : range (fun y => ((D.toSummands P Q hP hQ).black g y).1) =
        range fun x => (D.black g x).1 :=
      ((Q.projection_surjective L).range_comp _).symm.trans (congrArg range
        (funext fun x => congrArg Subtype.val (toSummands_black_projection g x)))
    rw [h]
    exact hD.additivity_black f g hc
  vacuumSectorLo I _ h h' hp := P.extendsToDouble_extend (hD.vacuumSectorLo I h h' hp) (hP _)
  vacuumSectorHi I _ h h' hp := Q.extendsToDouble_extend (hD.vacuumSectorHi I h h' hp) (hQ _)

/-- **Between irreducible nets, not both zero, exactly the nonzero defects are fully isotonic.** -/
theorem isFullyIsotonic_iff_nontrivial (hA : A.IsIrreducible) (hB : B.IsIrreducible) {K : Interval}
    (hK : Nontrivial (A.alg K).Elements ∨ Nontrivial (B.alg K).Elements) (I : BiInterval) :
    D.IsFullyIsotonic ↔ Nontrivial (D.alg I).Elements := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases hK with hK | hK
    · let J : Interval := ⟨I.lo, I.lo / 2, by linarith [I.lo_neg]⟩
      exact (h.white ((WhiteEmb.incl (J := J) (le_refl I.lo)
        (div_neg_of_neg_of_pos I.lo_neg two_pos)).comp (Interval.affine K J))).nontrivial
    · let J : Interval := ⟨I.hi / 2, I.hi, by linarith [I.hi_pos]⟩
      exact (h.black ((BlackEmb.incl (J := J) (half_pos I.hi_pos)
        (le_refl I.hi)).comp (Interval.affine K J))).nontrivial
  · have hs : ∀ J, Nontrivial (D.alg J).space := fun J => by
      by_contra hJ
      rw [not_nontrivial_iff_subsingleton] at hJ
      exact not_subsingleton (D.alg I).Elements (D.subsingleton_elements (I := J)
        ⟨fun _ _ => Subtype.ext (ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _)⟩ I)
    exact ⟨fun g => FurtherNotions.ConformalNets.injective_white D hA g,
      fun g => FurtherNotions.ConformalNets.injective_black D hB g⟩

end BicolouredNet

end ConformalNet

namespace FieldTheoryResults.ConformalNets

open ConformalNet FurtherNotions.ConformalNets

/-- **Every defect between finite conformal nets is a fully isotonic defect between summands of
them**, with the same algebras, on which the other summands act as zero. -/
theorem Defect.exists_isFullyIsotonic_toSummands {A B : FiniteNet} (D : Defect A B) :
    ∃ (P : Net.CentralFamily A.net) (Q : Net.CentralFamily B.net)
      (hP : ∀ {K : Interval} {I : BiInterval} (g : WhiteEmb K I), D.net.white g (P.proj K) = 1)
      (hQ : ∀ {K : Interval} {I : BiInterval} (g : BlackEmb K I), D.net.black g (Q.proj K) = 1),
      (D.net.toSummands P Q hP hQ).IsDefect ∧ (D.net.toSummands P Q hP hQ).IsFullyIsotonic := by
  obtain ⟨P, hP⟩ := D.net.exists_centralFamily_white A.isConformal
    (isSemisimple_of_isFinite A.isFinite).finiteDimensional_centreAlgebra
  obtain ⟨Q, hQ⟩ := D.net.exists_centralFamily_black B.isConformal
    (isSemisimple_of_isFinite B.isFinite).finiteDimensional_centreAlgebra
  have hmul : ∀ {C : Net} (R : Net.CentralFamily C) (K), (1 - R.proj K) * R.proj K = 0 :=
    fun {_} R K => by rw [sub_mul, one_mul, (R.isStarProjection K).isIdempotentElem.eq, sub_self]
  have hext : ∀ {C : Net} (R : Net.CentralFamily C) {K} (y : (R.summand.alg K).Elements),
      R.extend K y * R.proj K = 0 → y = 0 := fun {_} R {K} y h => by
    obtain ⟨x, rfl⟩ := R.projection_surjective K y
    rw [R.extend_projection, mul_assoc, (R.isStarProjection K).isIdempotentElem.eq,
      ← R.extend_projection] at h
    exact (R.projection_extend _).symm.trans ((congrArg _ h).trans (map_zero _))
  refine ⟨P, Q, fun {K _} g => ?_, fun {K _} g => ?_, D.isDefect.toSummands, fun g => ?_,
    fun g => ?_⟩
  · have h := (hP g _).2 (hmul P K)
    rw [map_sub, (D.net.white_oriented g).map_one] at h
    exact (sub_eq_zero.1 h).symm
  · have h := (hQ g _).2 (hmul Q K)
    rw [map_sub, (D.net.black_oriented g).map_one] at h
    exact (sub_eq_zero.1 h).symm
  · exact (injective_iff_map_eq_zero _).2 fun y h => hext P y ((hP g _).1 h)
  · exact (injective_iff_map_eq_zero _).2 fun y h => hext Q y ((hQ g _).1 h)

end FieldTheoryResults.ConformalNets
