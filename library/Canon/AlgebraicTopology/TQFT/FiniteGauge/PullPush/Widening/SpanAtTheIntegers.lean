import Canon.AlgebraicTopology.TQFT.FiniteGauge.PullPush

open CategoryTheory PrincipalBundle

noncomputable section

namespace PullPushWidening.SpanAtTheIntegers

open ClosedOrientedManifold

/-- The instance, fact one: for the integers (written multiplicatively) as gauge group and every
bordism `W : Y₀ → Y₁`, the correspondence of `W` has apex the groupoid of principal bundles over
`W`, and its legs are the two components of the 1-cell `Bun(W)` of `Fam_n` (restriction along the
incoming and the outgoing end). The bordism is arbitrary; the instance lies in the group. -/
theorem bunCorrespondence_multiplicative_int {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{0} n}
    (W : Cobordism Y₀ Y₁) :
    (W.bunCorrespondence (Multiplicative ℤ)).apex = Bun (Multiplicative ℤ) W.W ∧
      (W.bunCorrespondence (Multiplicative ℤ)).fst =
        (W.bunG (Multiplicative ℤ)).toBase ⋙ Comma.fst _ _ ∧
      (W.bunCorrespondence (Multiplicative ℤ)).snd =
        (W.bunG (Multiplicative ℤ)).toBase ⋙ Comma.snd _ _ :=
  ⟨rfl, rfl, rfl⟩

/-- The same instance, fact two: the group of the instance, the integers written
multiplicatively, is infinite; the source's finite `G` is dropped. -/
theorem infinite_multiplicative_int : Infinite (Multiplicative ℤ) :=
  Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective

/-- The trivial bundle `X × ℤ → X` (`ℤ` written multiplicatively), `ℤ` acting by right
translation. -/
abbrev trivialBundle (X : Type) [TopologicalSpace X] : PrincipalBundle.{0} (Multiplicative ℤ) X :=
  letI : MulAction (Multiplicative ℤ)ᵐᵒᵖ (X × Multiplicative ℤ) :=
    { smul a x := (x.1, x.2 * a.unop)
      one_smul x := Prod.ext rfl (mul_one x.2)
      mul_smul a b x := Prod.ext rfl (mul_assoc _ _ _).symm }
  haveI : ContinuousSMul (Multiplicative ℤ)ᵐᵒᵖ (X × Multiplicative ℤ) :=
    ⟨(continuous_fst.comp continuous_snd).prodMk
      ((continuous_snd.comp continuous_snd).mul (MulOpposite.continuous_unop.comp continuous_fst))⟩
  { E := X × Multiplicative ℤ
    proj := Prod.fst
    proj_smul := fun _ _ => rfl
    exists_trivialization := fun _ => ⟨
      { toOpenPartialHomeomorph := (Homeomorph.refl (X × Multiplicative ℤ)).toOpenPartialHomeomorph
        baseSet := Set.univ
        open_baseSet := isOpen_univ
        source_eq := by simp
        target_eq := by simp
        proj_toFun := fun _ _ => rfl }, True.intro, fun _ _ _ => rfl⟩ }

/-- Over a space with a point `x`, every principal bundle with group the integers has an infinite
group of automorphisms: the group acts on the total space by translations, and distinct elements
move a point of the fibre over `x` to distinct points. -/
theorem infinite_iso_self {X : Type} [TopologicalSpace X] (x : X)
    (P : PrincipalBundle.{0} (Multiplicative ℤ) X) : Infinite (P ≅ P) := by
  let act : Multiplicative ℤ → (P ≅ P) := fun g =>
    { hom := PrincipalBundle.Hom.mk ⟨fun p => MulOpposite.op g • p, continuous_const_smul _⟩
        (fun p => P.proj_smul _ p)
        (fun h p => by
          show MulOpposite.op g • h • p = h • MulOpposite.op g • p
          rw [smul_smul, smul_smul, mul_comm])
      inv := PrincipalBundle.Hom.mk ⟨fun p => (MulOpposite.op g)⁻¹ • p, continuous_const_smul _⟩
        (fun p => P.proj_smul _ p)
        (fun h p => by
          show (MulOpposite.op g)⁻¹ • h • p = h • (MulOpposite.op g)⁻¹ • p
          rw [smul_smul, smul_smul, mul_comm])
      hom_inv_id := PrincipalBundle.Hom.ext
        (ContinuousMap.ext fun p => inv_smul_smul (MulOpposite.op g) p)
      inv_hom_id := PrincipalBundle.Hom.ext
        (ContinuousMap.ext fun p => smul_inv_smul (MulOpposite.op g) p) }
  obtain ⟨e, hb, he⟩ := P.exists_trivialization x
  let p₀ : P.E := e.toOpenPartialHomeomorph.symm (x, 1)
  have hp₀ : p₀ ∈ e.source := e.mem_source.mpr (by rw [e.proj_symm_apply' hb]; exact hb)
  have hact : Function.Injective act := by
    intro g h hgh
    have hp : MulOpposite.op g • p₀ = MulOpposite.op h • p₀ :=
      congrArg (fun i : P ≅ P => (PrincipalBundle.Hom.toFun i.hom) p₀) hgh
    have hg := he p₀ hp₀ g
    have hh := he p₀ hp₀ h
    rw [hp, hh] at hg
    exact (mul_left_cancel hg).symm
  have := infinite_multiplicative_int
  exact Infinite.of_injective act hact

/-- The instance, a further fact: for every bordism `W` with a
point, the apex of the correspondence of `W` at the integers is non-empty (it holds the trivial
bundle) and every object of it has an infinite automorphism group. The weights `1/#Aut` of the
pull-push sums count automorphisms in the homotopy fibre of the outgoing leg; those are not
treated here. -/
theorem bunCorrespondence_multiplicative_int_apex {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{0} n}
    (W : Cobordism Y₀ Y₁) (x : W.W) :
    Nonempty (W.bunCorrespondence (Multiplicative ℤ)).apex ∧
      ∀ P : (W.bunCorrespondence (Multiplicative ℤ)).apex, Infinite (P ⟶ P) := by
  refine ⟨⟨(⟨trivialBundle W.W⟩ : Bun (Multiplicative ℤ) W.W)⟩, fun P => ?_⟩
  change Bun (Multiplicative ℤ) W.W at P
  change Infinite (P ⟶ P)
  exact @Infinite.of_injective _ _ (infinite_iso_self x P.of) (fun i => CoreHom.mk i)
    (fun a b h => congrArg CoreHom.iso h)

end PullPushWidening.SpanAtTheIntegers
