import Canon.Lemmas.ComplementaryLemmas.Hecke.Pair
import Canon.Lemmas.SingularCohomology.Basic
import Canon.NumberTheory.Automorphic.LocallySymmetric

/-!
# Hecke operators at a normal level

If the level `K` is normal in `GL_n(𝔸_{F,f})`, for instance if `n = 1`, then `KgK = gK`, both maps
of the Hecke correspondence of `g` start at `X_K` itself, and the operator `T_g` on the cohomology
of `X_K` is the pull-back along the right translation by `g`.  These operators form a Hecke action.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology NumberField IsDedekindDomain

namespace ComplementaryLemmas.LocallySymmetricSpace

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  (Kinf : Subgroup (GL (Fin n) (InfiniteAdeleRing F)))
  {K K' K'' : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))}

/-- Right translation by an element of `K` is the identity of `X_K`. -/
theorem translate_of_mem {k : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)} (hk : k ∈ K)
    (h : K ≤ K.map (MulAut.conj k).toMonoidHom) : translate Kinf k h = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun x => ?_
  induction x using Quotient.inductionOn with
  | h x =>
    refine Quotient.sound (DoubleCoset.rel_iff.2 ⟨1, one_mem _, (1, k⁻¹),
      Subgroup.mem_prod.2 ⟨one_mem _, K.inv_mem hk⟩, ?_⟩)
    ext1 <;> simp

/-- Right translation by `g`, followed by right translation by `h`, is right translation by `gh`. -/
theorem translate_comp_translate {g h : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (hg : K'' ≤ K'.map (MulAut.conj g).toMonoidHom) (hh : K' ≤ K.map (MulAut.conj h).toMonoidHom)
    (hgh : K'' ≤ K.map (MulAut.conj (g * h)).toMonoidHom) :
    (translate Kinf h hh).comp (translate Kinf g hg) = translate Kinf (g * h) hgh := by
  refine ContinuousMap.ext fun x => ?_
  induction x using Quotient.inductionOn with
  | h x =>
    refine congrArg (Quotient.mk _) ?_
    ext1 <;> simp [mul_assoc]

/-- The transfer along the identity is the identity. -/
theorem cochainTransfer_id {X : Type*} [TopologicalSpace X] {A : Type*} [AddCommGroup A] {i : ℕ}
    (φ : singularCochain X A i) : Published3.cochainTransfer (ContinuousMap.id X) φ = φ := by
  funext σ
  have h : Published3.simplexLifts (ContinuousMap.id X) σ = {σ} := by
    refine Set.ext fun τ => ?_
    have e : (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.id X))).app (op ⦋i⦌) τ = τ :=
      congrArg (fun f : TopCat.toSSet.obj (TopCat.of X) ⟶ _ => f.app (op ⦋i⦌) τ)
        (TopCat.toSSet.map_id (TopCat.of X))
    exact Eq.congr_left e
  rw [Published3.cochainTransfer, h, finsum_mem_singleton]

variable {R : Type*} [CommRing R] {i : ℕ}

/-- If `K ⊆ gKg⁻¹`, then `[KgK]` on the cochains of `X_K` is the pull-back along the right
translation by `g`. -/
theorem heckeCochain_of_le {g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)}
    (h : K ≤ K.map (MulAut.conj g).toMonoidHom)
    (φ : singularCochain (LocallySymmetricSpace Kinf K) R i) :
    heckeCochain Kinf K g φ = singularCochainMap R R i (translate Kinf g h) φ := by
  have key : ∀ L : Subgroup (GL (Fin n) (FiniteAdeleRing (𝓞 F) F)), L = K →
      ∀ (h₁ : L ≤ K.map (MulAut.conj 1).toMonoidHom) (h₂ : L ≤ K.map (MulAut.conj g).toMonoidHom),
      Published3.cochainTransfer (translate Kinf 1 h₁)
        (singularCochainMap R R i (translate Kinf g h₂) φ) =
          singularCochainMap R R i (translate Kinf g h) φ := by
    rintro L rfl h₁ h₂
    rw [translate_of_mem Kinf L.one_mem, cochainTransfer_id]
  exact key _ (inf_eq_left.2 h) _ _

/-- A normal level lies in its conjugates. -/
theorem le_map_conj_of_normal [K.Normal] (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) :
    K ≤ K.map (MulAut.conj g).toMonoidHom := fun k hk =>
  ⟨g⁻¹ * k * g, by simpa using ‹K.Normal›.conj_mem k hk g⁻¹, by simp [mul_assoc]⟩

/-- For a normal level `K` and `k, k' ∈ K`, the right translations of `X_K` by `kgk'` and by `g`
agree. -/
theorem translate_mul_mul [K.Normal] (g : GL (Fin n) (FiniteAdeleRing (𝓞 F) F)) {k k'}
    (hk : k ∈ K) (hk' : k' ∈ K) :
    translate Kinf (k * g * k') (le_map_conj_of_normal (K := K) _) =
      translate Kinf g (le_map_conj_of_normal g) := by
  rw [← translate_comp_translate Kinf (le_map_conj_of_normal (k * g)) (le_map_conj_of_normal k'),
    translate_of_mem Kinf hk', ContinuousMap.id_comp,
    ← translate_comp_translate Kinf (le_map_conj_of_normal k) (le_map_conj_of_normal g),
    translate_of_mem Kinf hk, ContinuousMap.comp_id]

variable (K R i)

/-- The Hecke action on the cohomology of `X_K` for a normal level `K`: the operator `T_g` is the
pull-back along the right translation by `g`. -/
noncomputable def heckeActionOfNormal [K.Normal]
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin n) (FiniteAdeleRing (𝓞 F) F))) K K] :
    NumberField.LocallySymmetricSpace.CohomologyHeckeAction Kinf K R i where
  op g := singularCohomologyB.map R R i (translate Kinf g (le_map_conj_of_normal g))
  op_one := by
    rw [translate_of_mem Kinf K.one_mem, singularCohomologyB.map_id]
    rfl
  op_mul_mem g k hk k' hk' := by rw [translate_mul_mul Kinf g hk hk']
  op_mul g h := by
    simp only [Hecke.heckeConv_indicator, natCast_zsmul]
    rw [Hecke.finsum_mulConst_smul
      (fun g => singularCohomologyB.map R R i (translate Kinf g (le_map_conj_of_normal (K := K) g)))
      (fun g k hk k' hk' => by rw [translate_mul_mul Kinf g hk hk'])
      (by simp [Subgroup.normalizer_eq_top]), Module.End.mul_eq_comp,
      ← singularCohomologyB.map_comp, translate_comp_translate]
  op_mk g φ := ⟨singularCocycleMap R R i (translate Kinf g (le_map_conj_of_normal g)) φ,
    (heckeCochain_of_le Kinf _ φ.1).symm, rfl⟩

/-- Every subgroup of `GL_1` over a commutative ring is normal. -/
theorem normal_glOne {A : Type*} [CommRing A] (K : Subgroup (GL (Fin 1) A)) : K.Normal :=
  ⟨fun k hk g => by
    have h : g * k = k * g := Units.ext (Matrix.ext fun a b => by
      fin_cases a
      fin_cases b
      simp [Matrix.mul_apply, mul_comm])
    rwa [h, mul_inv_cancel_right]⟩

/-- The Hecke action on the cohomology of `X_K` for `n = 1` and any level `K`: the operator `T_g` is
the pull-back along the right translation by `g`. -/
noncomputable def heckeActionGLOne (Kinf : Subgroup (GL (Fin 1) (InfiniteAdeleRing F)))
    (K : Subgroup (GL (Fin 1) (FiniteAdeleRing (𝓞 F) F)))
    [IsHeckeTriple (⊤ : Submonoid (GL (Fin 1) (FiniteAdeleRing (𝓞 F) F))) K K] :
    NumberField.LocallySymmetricSpace.CohomologyHeckeAction Kinf K R i :=
  haveI := normal_glOne K
  heckeActionOfNormal Kinf K R i

end ComplementaryLemmas.LocallySymmetricSpace
