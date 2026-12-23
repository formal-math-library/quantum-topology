import Canon.Lemmas.ComplementaryLemmas.Hecke.Pair
import Canon.NumberTheory.Automorphic.LocallySymmetric

/-!
# Hecke actions on a line

Let `(K, G)` be a Hecke pair. The eigenvalues of a common eigenvector of the Hecke operators are a
Hecke action on a line. Let `χ` be a character of `G` that is trivial on `K`. The double coset `KgK`
acts on the line of `χ` as `χ(g)` times the number of cosets of `K` in `KgK`.
-/

namespace ComplementaryLemmas.Hecke

variable {G : Type*} [Group G] {K : Subgroup G} [IsHeckeTriple (⊤ : Submonoid G) K K]

theorem map_finsum_mulConst {A B : Type*} [AddCommMonoid A] [AddCommMonoid B] (φ : A →+ B) (g h : G)
    (f : G → A) : φ (∑ᶠ D : DoubleCoset.Quotient (K : Set G) K, mulConst K g h D.out • f D.out) =
      ∑ᶠ D : DoubleCoset.Quotient (K : Set G) K, mulConst K g h D.out • φ (f D.out) := by
  rw [φ.map_finsum ((finite_mulConst_ne_zero (finite_leftCosets K) g h).subset
    fun D hD h0 => hD (by rw [h0, zero_smul]))]
  exact finsum_congr fun D => map_nsmul _ _ _

/-- A Hecke action on a line is given by numbers that multiply as the double cosets do. -/
def lineAction {A : Type*} [CommRing A] (χ : G → A) (h1 : χ 1 = 1)
    (hK : ∀ g, ∀ k ∈ K, ∀ k' ∈ K, χ (k * g * k') = χ g)
    (hmul : ∀ g h, χ g * χ h =
      ∑ᶠ D : DoubleCoset.Quotient (K : Set G) K, mulConst K g h D.out • χ D.out) :
    HeckeAction K A A where
  op g := algebraMap A (Module.End A A) (χ g)
  op_one := by rw [h1, map_one]
  op_mul_mem g k hk k' hk' := by rw [hK g k hk k' hk']
  op_mul g h := by
    simp only [heckeConv_indicator, natCast_zsmul]
    rw [← map_mul, hmul]
    exact map_finsum_mulConst (algebraMap A (Module.End A A)).toAddMonoidHom g h χ

section Eigenvector

variable {R M A N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Field A] [AddCommGroup N]
  [Module A N]

/-- The eigenvalues of a common eigenvector of the Hecke operators are a Hecke action on a line. -/
theorem exists_action_of_eigenvector (T : HeckeAction K R M)
    (φ : Module.End R M →+* Module.End A N) {x : N} (hx : x ≠ 0) {χ : G → A}
    (h : ∀ g, φ (T.op g) x = χ g • x) : ∃ m : HeckeAction K A A, ∀ g, m.op g 1 = χ g := by
  have hinj := smul_left_injective A hx
  refine ⟨lineAction χ (hinj ?_) (fun g k hk k' hk' => hinj ?_) fun g g' => hinj ?_,
    fun g => mul_one _⟩
  · exact (h 1).symm.trans (by rw [T.op_one, map_one, Module.End.one_apply]; exact (one_smul A x).symm)
  · exact (h _).symm.trans (by rw [T.op_mul_mem g k hk k' hk', h])
  · let ψ : Module.End R M →+ N :=
      { toFun := fun B => φ B x
        map_zero' := by rw [map_zero, LinearMap.zero_apply]
        map_add' := fun B C => by rw [map_add, LinearMap.add_apply] }
    have h2 := congrArg ψ (T.op_mul g g')
    simp only [heckeConv_indicator, natCast_zsmul] at h2
    refine Eq.trans ?_ (h2.trans ((map_finsum_mulConst ψ g g' _).trans
      ((finsum_congr fun D => congrArg _ (h _)).trans
        (map_finsum_mulConst ((smulAddHom A N).flip x) g g' χ).symm)))
    change (χ g * χ g') • x = φ (T.op g * T.op g') x
    rw [map_mul, Module.End.mul_apply, h, map_smul, h, smul_smul, mul_comm]

end Eigenvector

section Character

variable {R : Type*} [CommRing R] (χ : G →* Rˣ)

/-- The representation on the line of a character. -/
def lineRep : Representation R G R :=
  (Algebra.lmul R R).toMonoidHom.comp ((Units.coeHom R).comp χ)

variable (hχ : K ≤ χ.ker)

/-- The vector `1` of the line is fixed by `K`. -/
def lineVector : Representation.invariants ((lineRep χ).comp K.subtype) :=
  ⟨1, fun k => by
    have h : χ k = 1 := hχ k.2
    change (χ k : R) * 1 = 1
    rw [h, Units.val_one, one_mul]⟩

omit [IsHeckeTriple (⊤ : Submonoid G) K K] in
include hχ in
theorem apply_mul_mul {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) (g : G) : χ (k * g * k') = χ g := by
  rw [map_mul, map_mul, show χ k = 1 from hχ hk, show χ k' = 1 from hχ hk', one_mul, mul_one]

/-- The double coset of `g` acts on the line as `χ(g)` times the number of its cosets. -/
theorem doubleCosetOp_lineVector (g : G) :
    doubleCosetOp (lineRep χ) (finite_leftCosets K) g (lineVector χ hχ) =
      ((leftCosets K g).ncard * χ g : R) • lineVector χ hχ := by
  refine Subtype.ext ?_
  have h (c : G ⧸ K) (hc : c ∈ (finite_leftCosets K g).toFinset) :
      lineRep χ c.out (lineVector χ hχ).1 = χ g := by
    rw [Set.Finite.mem_toFinset, ← QuotientGroup.out_eq' c, mk_mem_leftCosets_iff] at hc
    obtain ⟨k, hk, k', hk', e⟩ := hc
    change (χ c.out : R) * 1 = _
    rw [mul_one, e, apply_mul_mul χ hχ hk hk']
  rw [coe_doubleCosetOp_apply, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
    ← Set.ncard_eq_toFinset_card _ (finite_leftCosets K g)]
  exact (mul_one _).symm

/-- The Hecke action on the line of a character `χ` that is trivial on `K`. -/
noncomputable def characterAction : HeckeAction K R R :=
  lineAction (fun g => (leftCosets K g).ncard * χ g)
    ((mul_one _).symm.trans (congrArg Subtype.val ((doubleCosetOp_lineVector χ hχ 1).symm.trans
      (LinearMap.congr_fun (doubleCosetOp_one _ _) _))))
    (fun g k hk k' hk' => by rw [leftCosets_congr hk hk', apply_mul_mul χ hχ hk hk']) fun g h => by
      let ψ : Module.End R (Representation.invariants ((lineRep χ).comp K.subtype)) →+ R :=
        { toFun := fun T => (T (lineVector χ hχ)).1
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have hψ (g : G) : ψ (doubleCosetOp (lineRep χ) (finite_leftCosets K) g) =
          (leftCosets K g).ncard * χ g :=
        (congrArg Subtype.val (doubleCosetOp_lineVector χ hχ g)).trans (mul_one _)
      refine Eq.trans ?_ ((congrArg ψ (doubleCosetOp_mul (lineRep χ) (finite_leftCosets K) g h)).trans
        ((map_finsum_mulConst ψ g h _).trans (finsum_congr fun D => congrArg _ (hψ _))))
      change _ = (doubleCosetOp (lineRep χ) (finite_leftCosets K) g (doubleCosetOp (lineRep χ)
        (finite_leftCosets K) h (lineVector χ hχ))).1
      rw [doubleCosetOp_lineVector, map_smul, doubleCosetOp_lineVector, smul_smul, mul_comm]
      exact (mul_one _).symm

theorem characterAction_op_apply_one (g : G) :
    (characterAction χ hχ).op g 1 = (leftCosets K g).ncard * χ g :=
  mul_one _

end Character

end ComplementaryLemmas.Hecke
