/-
The bound for the signature on the primitive classes of a piece with an infinite cyclic covering.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CohomologyWang
import Canon.Lemmas.CassonGordon.CyclicCoverBound.Isotropy
import Canon.Lemmas.CassonGordon.CyclicCoverBound.PrimitivePart
import Canon.Lemmas.CassonGordon.Signature.SignatureOn
import Canon.Lemmas.SingularCohomology.MayerVietoris

/-!
# The signature of a cyclic cover branched over a disc

Let `g` be an orientation preserving homeomorphism with `g ^ N = 1` of a closed oriented
`4`-manifold `X`, `U` an invariant open set and `U₀ ⊆ U` an open set with an infinite cyclic
covering `p : E → U₀` to which `g` lifts, the cohomology of `E` having finite dimension.  The
transfers of the classes of `E` with compact support span an isotropic subspace of the primitive
classes of `U`, and the Wang sequence shows that it fills all but `φ(N)` of half of them: on the
primitive classes of `U` the signature is at most `φ(N)` in absolute value.

## Main results

* `CassonGordon.natAbs_signatureOn_le_of_isotropic`: the linear algebra of an isotropic subspace.
* `CassonGordon.finrank_primitive_three_le`, `CassonGordon.finrank_inf_ker_map_coverProj_le`:
  the ranks read off the Wang sequence.
* `CassonGordon.natAbs_signatureOn_primitive_le`: the bound.
* `CassonGordon.finrank_primitive_eq_of_forget`: duality between the degrees `1` and `3`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set CyclicCovering Module Submodule
  QuadraticMap Polynomial

noncomputable section

namespace CassonGordon

section LinearAlgebra

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Rank and nullity of a map on a subspace. -/
theorem finrank_map_add_finrank_inf_ker (f : V →ₗ[K] W) (P : Submodule K V)
    [FiniteDimensional K P] :
    finrank K (P.map f) + finrank K ↥(P ⊓ LinearMap.ker f) = finrank K P := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict P)
  rw [LinearMap.range_domRestrict] at h
  have h2 : finrank K (LinearMap.ker (f.domRestrict P)) = finrank K ↥(P ⊓ LinearMap.ker f) :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  omega

/-- A map killing the values of an endomorphism of an invariant subspace of finite dimension has
rank at most the nullity of the endomorphism. -/
theorem finrank_map_le_finrank_inf_ker (f : V →ₗ[K] W) (S : Module.End K V) (P : Submodule K V)
    [FiniteDimensional K P] (hS : ∀ x ∈ P, S x ∈ P ∧ f (S x) = 0) :
    finrank K (P.map f) ≤ finrank K ↥(P ⊓ LinearMap.ker S) := by
  have h1 := finrank_map_add_finrank_inf_ker f P
  have h2 := finrank_map_add_finrank_inf_ker S P
  have h3 : finrank K (P.map S) ≤ finrank K ↥(P ⊓ LinearMap.ker f) :=
    Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 hS)
  omega

/-- The kernel of a pairing with a subspace `I`, inside a subspace `A`, has codimension at most
the dimension of `I`. -/
theorem finrank_le_add_of_orthogonal_le [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K)
    {A I C : Submodule K V} (h : ∀ x ∈ A, (∀ y ∈ I, B x y = 0) → x ∈ C) :
    finrank K A ≤ finrank K C + finrank K I := by
  let f : V →ₗ[K] Module.Dual K I := I.subtype.dualMap ∘ₗ B
  have h1 := finrank_map_add_finrank_inf_ker f A
  have h2 : finrank K (A.map f) ≤ finrank K I :=
    (Submodule.finrank_le _).trans Subspace.dual_finrank_eq.le
  have h3 : finrank K ↥(A ⊓ LinearMap.ker f) ≤ finrank K C :=
    Submodule.finrank_mono fun x hx =>
      h x hx.1 fun y hy => LinearMap.congr_fun (show f x = 0 from hx.2) ⟨y, hy⟩
  omega

/-- The kernel of a pairing with a subspace `I` containing a subspace `R` orthogonal to `A`, inside
`A`, has codimension at most the excess of the dimension of `I` over that of `R`. -/
theorem finrank_add_le_of_orthogonal_le [FiniteDimensional K V] (B : V →ₗ[K] V →ₗ[K] K)
    {A I C R : Submodule K V} (hRI : R ≤ I) (hR : ∀ x ∈ A, ∀ y ∈ R, B x y = 0)
    (h : ∀ x ∈ A, (∀ y ∈ I, B x y = 0) → x ∈ C) :
    finrank K A + finrank K R ≤ finrank K C + finrank K I := by
  let f : V →ₗ[K] Module.Dual K I := I.subtype.dualMap ∘ₗ B
  have h1 := finrank_map_add_finrank_inf_ker f A
  have h2 : A.map f ≤ (R.submoduleOf I).dualAnnihilator := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).2 fun y hy => hR x hx _ hy
  have h4 := Subspace.finrank_add_finrank_dualAnnihilator_eq (R.submoduleOf I)
  rw [(Submodule.submoduleOfEquivOfLe hRI).finrank_eq] at h4
  have h5 := Submodule.finrank_mono h2
  have h3 : finrank K ↥(A ⊓ LinearMap.ker f) ≤ finrank K C :=
    Submodule.finrank_mono fun x hx =>
      h x hx.1 fun y hy => LinearMap.congr_fun (show f x = 0 from hx.2) ⟨y, hy⟩
  omega

/-- The image of a subspace falls short of that of a smaller one by no more than the subspace
itself does. -/
theorem finrank_map_add_le_of_le (f : V →ₗ[K] W) {P Q : Submodule K V} [FiniteDimensional K P]
    (h : Q ≤ P) : finrank K (P.map f) + finrank K Q ≤ finrank K (Q.map f) + finrank K P := by
  have : FiniteDimensional K Q := Submodule.finiteDimensional_of_le h
  have h1 := finrank_map_add_finrank_inf_ker f P
  have h2 := finrank_map_add_finrank_inf_ker f Q
  have h3 : finrank K ↥(Q ⊓ LinearMap.ker f) ≤ finrank K ↥(P ⊓ LinearMap.ker f) :=
    Submodule.finrank_mono (inf_le_inf_right _ h)
  omega

/-- **An isotropic subspace bounds the signature.**  On a subspace without radical the signature
is at most the dimension less twice that of an isotropic subspace. -/
theorem natAbs_signatureOn_le_of_isotropic {H : Type*} [AddCommGroup H] [Module ℚ H]
    [FiniteDimensional ℚ H] (B : LinearMap.BilinForm ℚ H) (hB : B.IsSymm) {A I : Submodule ℚ H}
    (hnd : ∀ x ∈ A, (∀ y ∈ A, B x y = 0) → x = 0) (hIA : I ≤ A)
    (hI : ∀ x ∈ I, B x x = 0) {m : ℕ} (hm : finrank ℚ A ≤ m + 2 * finrank ℚ I) :
    (B.signatureOn A).natAbs ≤ m := by
  let Q := B.toQuadraticMap.restrict A
  have hrad : finrank ℚ Q.radical = 0 := by
    rw [finrank_eq_zero (R := ℚ), Submodule.eq_bot_iff]
    intro x hx
    refine Subtype.ext (hnd x x.2 fun y hy => ?_)
    have hpol := (mem_radical_iff'.1 hx).2 ⟨y, hy⟩
    have h0 : Q x = 0 := (mem_radical_iff'.1 hx).1
    change B ((x : H) + y) ((x : H) + y) = B y y at hpol
    change B (x : H) x = 0 at h0
    simp only [map_add, LinearMap.add_apply, h0, hB.eq y (x : H), zero_add] at hpol
    linarith
  have hval : ∀ x ∈ I.submoduleOf A, Q x = 0 := fun x hx => hI x hx
  have hdim : finrank ℚ (I.submoduleOf A) = finrank ℚ I :=
    (Submodule.submoduleOfEquivOfLe hIA).finrank_eq
  have h1 := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q) (V := I.submoduleOf A)
    fun x hx => (hval x hx).le
  have h2 := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := I.submoduleOf A)
    fun x hx => le_of_eq (by rw [neg_apply, hval x hx, neg_zero])
  rw [sigPos_neg] at h2
  have h3 := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  rw [hrad] at h3
  change ((sigPos Q : ℤ) - sigNeg Q).natAbs ≤ m
  omega

end LinearAlgebra

/-- The action on cohomology of a map of finite order has finite order. -/
theorem map_pow_eq_one {Z : Type} [TopologicalSpace Z] {f : C(Z, Z)} {N : ℕ}
    (hf : ∀ z, (f : Z → Z)^[N] z = z) (k : ℕ) :
    (singularCohomologyB.map ℚ ℚ k f : Module.End ℚ (singularCohomologyB ℚ Z ℚ k)) ^ N = 1 := by
  have h : ∀ m, (singularCohomologyB.map ℚ ℚ k f : Module.End ℚ (singularCohomologyB ℚ Z ℚ k)) ^ m
      = singularCohomologyB.map ℚ ℚ k ⟨(f : Z → Z)^[m], f.continuous.iterate m⟩ := fun m => by
    induction m with
    | zero => exact (singularCohomologyB.map_id ℚ ℚ k).symm
    | succ m ih =>
      rw [pow_succ, ih, Module.End.mul_eq_comp, ← singularCohomologyB.map_comp]
      congr 1
      exact ContinuousMap.ext fun z => (Function.iterate_succ_apply' f m z).symm
  rw [h, show (⟨(f : Z → Z)^[N], f.continuous.iterate N⟩ : C(Z, Z)) = ContinuousMap.id Z from
    ContinuousMap.ext hf, singularCohomologyB.map_id]
  rfl

/-- Pull-backs along commuting maps commute. -/
theorem map_map_comm {A B A' B' : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace A'] [TopologicalSpace B'] {f : C(A, B)} {f' : C(A', B')} {a : C(A, A')}
    {b : C(B, B')} (h : ∀ x, f' (a x) = b (f x)) (k : ℕ) (c : singularCohomologyB ℚ B' ℚ k) :
    singularCohomologyB.map ℚ ℚ k f (singularCohomologyB.map ℚ ℚ k b c) =
      singularCohomologyB.map ℚ ℚ k a (singularCohomologyB.map ℚ ℚ k f' c) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    ← singularCohomologyB.map_comp, show b.comp f = f'.comp a from
      ContinuousMap.ext fun x => (h x).symm]

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [AddAction ℤ E]
  {U₀ : Set X} {p : E → ↥U₀} (hp : IsAddQuotientCoveringMap p ℤ) {N : ℕ} (hN : 0 < N)
  {G : C(E, E)} {g₀ : C(↥U₀, ↥U₀)} (hG : ∀ e, (G : E → E)^[N] e = e)
  (hg₀ : ∀ y, (g₀ : ↥U₀ → ↥U₀)^[N] y = y) (hGp : ∀ e, p (G e) = g₀ (p e))
  (hGd : ∀ e, G ((1 : ℤ) +ᵥ e) = (1 : ℤ) +ᵥ G e)

include hGd in
/-- The deck transformation minus the identity commutes with the lift and preserves the
primitive part. -/
theorem deck_sub_one_mem {k : ℕ} {x : singularCohomologyB ℚ E ℚ k}
    (hx : x ∈ primitivePart N (singularCohomologyB.map ℚ ℚ k G)) :
    (singularCohomologyB.map ℚ ℚ k (deck hp 1) - 1 : Module.End ℚ _) x ∈
        primitivePart N (singularCohomologyB.map ℚ ℚ k G) ∧
      wangConnecting hp k
        ((singularCohomologyB.map ℚ ℚ k (deck hp 1) - 1 : Module.End ℚ _) x) = 0 :=
  ⟨Submodule.sub_mem _ (apply_mem_primitivePart (singularCohomologyB.map ℚ ℚ k (deck hp 1))
    (fun y => map_map_comm (fun z => (hGd z).symm) k y) hx) hx,
    (wangConnecting_eq_zero_iff hp _).2 ⟨x, rfl⟩⟩

include hN hG hGp hGd in
/-- A primitive class of the base that dies upstairs is the connecting image of a primitive
class. -/
theorem exists_wangConnecting_eq {k : ℕ} {y : singularCohomologyB ℚ ↥U₀ ℚ (k + 1)}
    (hy : y ∈ primitivePart N (singularCohomologyB.map ℚ ℚ (k + 1) g₀))
    (h0 : singularCohomologyB.map ℚ ℚ (k + 1) (proj hp) y = 0) :
    y ∈ (primitivePart N (singularCohomologyB.map ℚ ℚ k G)).map (wangConnecting hp k) := by
  rw [← primitivePart_inf_range hN (map_pow_eq_one hG k) (wangConnecting hp k)
    (wangConnecting_map hp g₀ G hGp hGd)]
  exact ⟨hy, (map_proj_eq_zero_iff hp y).1 h0⟩

include hN hg₀ hGp in
/-- A primitive class upstairs fixed by the deck transformation comes from a primitive class of
the base. -/
theorem exists_map_proj_eq {k : ℕ} {x : singularCohomologyB ℚ E ℚ (k + 1)}
    (hx : x ∈ primitivePart N (singularCohomologyB.map ℚ ℚ (k + 1) G))
    (hd : (singularCohomologyB.map ℚ ℚ (k + 1) (deck hp 1) - 1 : Module.End ℚ _) x = 0) :
    x ∈ (primitivePart N (singularCohomologyB.map ℚ ℚ (k + 1) g₀)).map
      (singularCohomologyB.map ℚ ℚ (k + 1) (proj hp)) := by
  rw [← primitivePart_inf_range hN (map_pow_eq_one hg₀ (k + 1))
    (singularCohomologyB.map ℚ ℚ (k + 1) (proj hp))
    (T' := singularCohomologyB.map ℚ ℚ (k + 1) G) (map_map_comm (fun z => hGp z) (k + 1))]
  exact ⟨hx, (map_deck_eq_self_iff hp x).1 (sub_eq_zero.1 hd)⟩

include hN hG hg₀ hGp hGd in
/-- **The ranks of degree three.**  If the primitive part in degree `4` of `U₀` vanishes, the
primitive part in degree `3` is at most the image of that of degree `2` in `E`. -/
theorem finrank_primitive_three_le [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 2)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 3)]
    (h4 : primitivePart N (singularCohomologyB.map ℚ ℚ 4 g₀) = ⊥) :
    finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 g₀)) ≤
      finrank ℚ ((primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀)).map
        (singularCohomologyB.map ℚ ℚ 2 (proj hp))) := by
  let P := primitivePart N (singularCohomologyB.map ℚ ℚ 3 G)
  let S : Module.End ℚ (singularCohomologyB ℚ E ℚ 3) :=
    singularCohomologyB.map ℚ ℚ 3 (deck hp 1) - 1
  -- on degree three the deck transformation minus the identity is onto, hence injective
  have hsurj : P ≤ P.map S := fun x hx => by
    have hd : wangConnecting hp 3 x = 0 := (Submodule.mem_bot ℚ).1 <| h4 ▸
      apply_mem_primitivePart (wangConnecting hp 3) (wangConnecting_map hp g₀ G hGp hGd) hx
    have hr : x ∈ LinearMap.range S := (wangConnecting_eq_zero_iff hp x).1 hd
    rw [← primitivePart_inf_range hN (map_pow_eq_one hG 3) S fun y => ?_]
    · exact ⟨hx, hr⟩
    · have hc := map_map_comm (f := deck hp 1) (f' := deck hp 1) (a := G) (b := G)
        (fun z => (hGd z).symm) 3 y
      simp only [S, LinearMap.sub_apply, Module.End.one_apply, map_sub, hc]
  have hker : finrank ℚ ↥(P ⊓ LinearMap.ker S) = 0 := by
    have h1 := finrank_map_add_finrank_inf_ker S P
    have h2 := Submodule.finrank_mono hsurj
    omega
  -- so the degree three classes of the base die upstairs
  have hle : primitivePart N (singularCohomologyB.map ℚ ℚ 3 g₀) ≤
      (primitivePart N (singularCohomologyB.map ℚ ℚ 2 G)).map (wangConnecting hp 2) := fun y hy => by
    refine exists_wangConnecting_eq hp hN hG hGp hGd hy ?_
    have hmem : singularCohomologyB.map ℚ ℚ 3 (proj hp) y ∈ P ⊓ LinearMap.ker S :=
      ⟨apply_mem_primitivePart _ (map_map_comm (fun z => hGp z) 3) hy,
        sub_eq_zero.2 ((map_deck_eq_self_iff hp _).2 ⟨y, rfl⟩)⟩
    rwa [Submodule.finrank_eq_zero.1 hker, Submodule.mem_bot] at hmem
  refine (Submodule.finrank_mono hle).trans ((finrank_map_le_finrank_inf_ker _
    (singularCohomologyB.map ℚ ℚ 2 (deck hp 1) - 1) _
    fun x hx => deck_sub_one_mem hp hGd hx).trans (Submodule.finrank_mono ?_))
  exact fun x hx => exists_map_proj_eq hp hN hg₀ hGp hx.1 hx.2

include hN hG hg₀ hGp hGd in
/-- **The classes that die upstairs.**  They are at most those that die in the base and the
primitive part in degree `1` of the base. -/
theorem finrank_inf_ker_map_coverProj_le [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 1)]
    (hE₀ : primitivePart N (singularCohomologyB.map ℚ ℚ 0 G) = ⊥)
    {A : Submodule ℚ (singularCohomologyB ℚ X ℚ 2)} [FiniteDimensional ℚ A]
    (hA : A.map (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀)) ≤
      primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀)) :
    finrank ℚ ↥(A ⊓ LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (coverProj hp))) ≤
      finrank ℚ ↥(A ⊓ LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀))) +
        finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀)) := by
  let r := singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀)
  let π := singularCohomologyB.map ℚ ℚ 2 (proj hp)
  let C : Submodule ℚ (singularCohomologyB ℚ X ℚ 2) :=
    A ⊓ LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (coverProj hp))
  have : FiniteDimensional ℚ C := Submodule.finiteDimensional_of_le inf_le_left
  have h1 := finrank_map_add_finrank_inf_ker r C
  have h2 : finrank ℚ ↥(C ⊓ LinearMap.ker r) ≤ finrank ℚ ↥(A ⊓ LinearMap.ker r) :=
    Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
  have h3 : C.map r ≤
      (primitivePart N (singularCohomologyB.map ℚ ℚ 1 G)).map (wangConnecting hp 1) := by
    rintro _ ⟨x, hx, rfl⟩
    refine exists_wangConnecting_eq hp hN hG hGp hGd (hA ⟨x, hx.1, rfl⟩) ?_
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    exact hx.2
  have h4 := finrank_map_le_finrank_inf_ker (wangConnecting hp 1)
    (singularCohomologyB.map ℚ ℚ 1 (deck hp 1) - 1)
    (primitivePart N (singularCohomologyB.map ℚ ℚ 1 G)) fun x hx => deck_sub_one_mem hp hGd hx
  have h5 : primitivePart N (singularCohomologyB.map ℚ ℚ 1 G) ⊓ LinearMap.ker
      (singularCohomologyB.map ℚ ℚ 1 (deck hp 1) - 1 : Module.End ℚ _) ≤
      (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀)).map
        (singularCohomologyB.map ℚ ℚ 1 (proj hp)) :=
    fun x hx => exists_map_proj_eq hp hN hg₀ hGp hx.1 hx.2
  -- the pull-back is injective on the primitive classes of degree one
  have hinj : Function.Injective ((singularCohomologyB.map ℚ ℚ 1 (proj hp)).domRestrict
      (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀))) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_
    have h := exists_wangConnecting_eq hp hN hG hGp hGd y.2 hy
    rwa [hE₀, Submodule.map_bot, Submodule.mem_bot] at h
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀)) :=
    Module.Finite.of_injective _ hinj
  calc finrank ℚ C = finrank ℚ (C.map r) + finrank ℚ ↥(C ⊓ LinearMap.ker r) := h1.symm
    _ ≤ finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀)) +
        finrank ℚ ↥(A ⊓ LinearMap.ker r) := add_le_add ((Submodule.finrank_mono h3).trans
      (h4.trans ((Submodule.finrank_mono h5).trans (Submodule.finrank_map_le _ _)))) h2
    _ = _ := add_comm _ _

variable [T2Space X] [CompactSpace X] {O : singularChain X 4 → X → Prop}

/-- The intersection form is invariant under an orientation preserving homeomorphism. -/
theorem selfPairing_map (hO : IsOrientation O) (g : X ≃ₜ X)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) {k : ℕ} (hk : k + k = 4)
    (x y : singularCohomologyB ℚ X ℚ k) :
    Oriented.selfPairing hO hk (singularCohomologyB.map ℚ ℚ k (g : C(X, X)) x)
      (singularCohomologyB.map ℚ ℚ k (g : C(X, X)) y) = Oriented.selfPairing hO hk x y := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
  exact Oriented.cupPairing_singularCochainMap hO hO g hgO isOpen_univ hk
    (by rw [cocyclesOn_univ]; exact hφ) (mem_compactSupportCocycles_univ hψ)

omit [T2Space X] [CompactSpace X] in
/-- A polynomial in the action of `g` preserves the classes supported in an invariant set. -/
theorem aeval_mem_classesIn {U : Set X} (g : X ≃ₜ X) (hgU : g ⁻¹' U = U) (a : ℚ[X]) {k : ℕ}
    {x : singularCohomologyB ℚ X ℚ k} (hx : x ∈ classesIn U k) :
    aeval (singularCohomologyB.map ℚ ℚ k (g : C(X, X)) : Module.End ℚ _) a x ∈ classesIn U k :=
  Subquotient.aeval_apply_mem _ (fun y hy => by
    obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hy
    have h := singularCochainMap_mem_compactSupportCocycles g hφ
    rw [hgU] at h
    exact mk_mem_classesIn h) a hx

/-- The pairing with a primitive class sees only the primitive part. -/
theorem exists_forall_selfPairing_aeval (hO : IsOrientation O) (g : X ≃ₜ X)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) (hN : 0 < N)
    (hgN : ∀ x, (g : X → X)^[N] x = x) :
    ∃ e : ℚ[X], ∀ x : singularCohomologyB ℚ X ℚ 2,
      aeval (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) : Module.End ℚ _) e x ∈
        primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ∧
      ∀ y ∈ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))),
        Oriented.selfPairing hO (show 2 + 2 = 4 from rfl) y
          (aeval (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) : Module.End ℚ _) e x) =
            Oriented.selfPairing hO (show 2 + 2 = 4 from rfl) y x := by
  have hT := map_pow_eq_one (f := (g : C(X, X))) hgN 2
  obtain ⟨e, b, h⟩ := exists_primitivePart_add hN hT
  refine ⟨e, fun x => ⟨(h x).1, fun y hy => ?_⟩⟩
  conv_rhs => rw [(h x).2.1, map_add]
  rw [apply_aeval_eq_zero hN _ hT (selfPairing_map hO g hgO _) hy, add_zero]

/-- A class orthogonal to the primitive classes of `U` which is primitive restricts to zero
on `U`. -/
theorem map_subsetInclusion_eq_zero_of_orthogonal (hO : IsOrientation O) (g : X ≃ₜ X)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) (hN : 0 < N)
    (hgN : ∀ x, (g : X → X)^[N] x = x) {U : Set X} (hU : IsOpen U) (hgU : g ⁻¹' U = U)
    {x : singularCohomologyB ℚ X ℚ 2}
    (hx : x ∈ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))))
    (h : ∀ y ∈ classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))),
      Oriented.selfPairing hO (show 2 + 2 = 4 from rfl) x y = 0) :
    singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U) x = 0 := by
  obtain ⟨e, he⟩ := exists_forall_selfPairing_aeval hO g hgO hN hgN
  obtain ⟨b, hb, rfl⟩ := exists_cocycleClass_eq x
  have hbU := Oriented.mem_coboundariesOn_of_orthogonal hO (by decide)
    (show 2 + 2 = 4 from rfl) hU hb fun y hy =>
      ((he y).2 _ hx).symm.trans (h _ ⟨aeval_mem_classesIn g hgU e hy, (he y).1⟩)
  obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hbU
  refine singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2
    ⟨singularCochainMap ℚ ℚ 1 (subsetInclusion U) β, ?_⟩)
  rw [← singularCochainMap_singularCoboundary, coe_singularCocycleMap]
  exact (funext fun σ => sub_eq_zero.1 
    (hβ (singularSimplexMap 2 (subsetInclusion U) σ) fun t =>
      (SingularSimplex.toMap σ t).2)).symm

variable [T2Space E]

include hp hN hG hg₀ hGp hGd in
/-- **An isotropic subspace.**  `U₀ ⊆ U` are open, `U` invariant under `g`, `G` and `g₀` are `g` on
`E` and `U₀`.  Let `A` be the primitive classes of `U` and `R` those which die on `U`; they are the
radical of `A`.  If the classes of `A` dying on `U₀`, the primitive part of degree one of `U₀` and
the classes of degree two of `U₀` outside the image of `A` exceed the primitive part of degree
three of `U₀` and `R` by at most `d`, then `A` has an invariant isotropic subspace above `R` of
twice whose dimension the dimensions of `A` and `R` exceed by at most `d`. -/
theorem exists_isotropic_primitive (hO : IsOrientation O) (g : X ≃ₜ X)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) (hgN : ∀ x, (g : X → X)^[N] x = x)
    (hg₀g : ∀ y, (g₀ y : X) = g y) {U : Set X} (hU : IsOpen U) (hgU : g ⁻¹' U = U)
    (hU₀ : IsOpen U₀) (hU₀U : U₀ ⊆ U)
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 1)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 2)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 3)]
    (hE₀ : primitivePart N (singularCohomologyB.map ℚ ℚ 0 G) = ⊥)
    (h4 : primitivePart N (singularCohomologyB.map ℚ ℚ 4 g₀) = ⊥)
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀))] {d : ℕ}
    (hdim : finrank ℚ ↥(classesIn U 2 ⊓
          primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
            LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀))) +
        finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀)) +
        finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀)) ≤
      d + finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 g₀)) +
        finrank ℚ ((classesIn U 2 ⊓
          primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))).map
            (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀))) +
        finrank ℚ ↥(classesIn U 2 ⊓
          primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
            LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)))) :
    ∃ I ≤ classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))),
      (∀ x ∈ I, singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) x ∈ I) ∧
      I ≤ (Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).orthogonal I ∧
      classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
          (Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).orthogonal
            (classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))) =
        classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
          LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) ∧
      classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
          LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) ≤ I ∧
      finrank ℚ ↥(classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))) +
          finrank ℚ ↥(classesIn U 2 ⊓
            primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
              LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U))) ≤
        d + 2 * finrank ℚ I := by
  let B := Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)
  let T : Module.End ℚ (singularCohomologyB ℚ X ℚ 2) :=
    singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))
  let A := classesIn U 2 ⊓ primitivePart N T
  let q := singularCohomologyB.map ℚ ℚ 2 (coverProj hp)
  have : FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ 2) :=
    Oriented.finiteDimensional_middle hO (by decide) rfl
  have hrest : ∀ c, singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀) (T c) =
      singularCohomologyB.map ℚ ℚ 2 g₀
        (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀) c) :=
    map_map_comm (fun y => hg₀g y) 2
  have hq : ∀ c, q (T c) = singularCohomologyB.map ℚ ℚ 2 G (q c) :=
    map_map_comm (fun e => (congrArg Subtype.val (hGp e)).trans (hg₀g _)) 2
  let r₀ := singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀)
  let R := A ⊓ LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U))
  -- the classes that die on `U` are orthogonal to all classes of `U`
  have hRA : ∀ x ∈ R, ∀ y ∈ A, B x y = 0 := fun x hx y hy => by
    obtain ⟨b, hb, rfl⟩ := exists_cocycleClass_eq x
    obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hy.1
    have h0 : cocycleClass hb ∈ LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) :=
      hx.2
    have hb' : b ∈ cocyclesOn (univ : Set X) 2 := by rw [cocyclesOn_univ]; exact hb
    show Oriented.cupPairing O univ b φ = 0
    rw [← Oriented.cupPairing_eq_of_subset hO (show 2 + 2 = 4 from rfl) hU isOpen_univ
      (subset_univ U) hb' hφ]
    refine Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO hU (show 2 + 2 = 4 from rfl) ?_ hφ
    obtain ⟨β, hβ⟩ := mem_singularCoboundaries_succ_iff.1
      (singularCohomologyB.mk_eq_zero_iff.1 (LinearMap.mem_ker.1 h0))
    refine mem_coboundariesOn_succ.2 ⟨extendByZero U β, ?_⟩
    rw [isVanishingOn_iff_restriction_eq_zero (R := ℚ), map_sub,
      singularCochainMap_singularCoboundary, singularCochainMap_subsetInclusion_extendByZero, hβ,
      coe_singularCocycleMap, sub_self]
  have hR : A ⊓ B.orthogonal A = R := by
    refine le_antisymm (fun x hx => ⟨hx.1, ?ker⟩) fun x hx => ⟨hx.1, fun y hy => ?orth⟩
    case ker =>
      exact map_subsetInclusion_eq_zero_of_orthogonal hO g hgO hN hgN hU hgU hx.1.2 fun y hy =>
        ((Oriented.selfPairing_isSymm hO rfl (by decide)).eq x y).trans (hx.2 y hy)
    case orth =>
      show B y x = 0
      rw [(Oriented.selfPairing_isSymm hO rfl (by decide)).eq]
      exact hRA x hx y hy
  -- the classes that die on `E` and the others
  have hsum : finrank ℚ (A.map q) + finrank ℚ ↥(A ⊓ LinearMap.ker q) = finrank ℚ A :=
    finrank_map_add_finrank_inf_ker q A
  have hk := finrank_inf_ker_map_coverProj_le hp hN hG hg₀ hGp hGd hE₀ (A := A) fun _ hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    exact apply_mem_primitivePart _ hrest hx.2
  have hqr : A.map q = (A.map r₀).map (singularCohomologyB.map ℚ ℚ 2 (proj hp)) := by
    rw [← Submodule.map_comp, ← singularCohomologyB.map_comp]
    rfl
  have h3 := finrank_primitive_three_le hp hN hG hg₀ hGp hGd h4
  have h3' := finrank_map_add_le_of_le (singularCohomologyB.map ℚ ℚ 2 (proj hp))
    (P := primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀)) (Q := A.map r₀)
    (Submodule.map_le_iff_le_comap.2 fun x hx => apply_mem_primitivePart r₀ hrest hx.2)
  rw [← hqr] at h3'
  -- the transfers are isotropic
  let I : Submodule ℚ (singularCohomologyB ℚ X ℚ 2) :=
    Submodule.span ℚ {x | x ∈ A ∧ q x = 0 ∧
      ∃ φ ∈ compactSupportCocycles (univ : Set E) 2, ∀ (ψ : singularCochain X ℚ 2)
        (hψ : ψ ∈ singularCocyclesB ℚ X ℚ 2), cocycleClass hψ ∈ primitivePart N T →
          B (cocycleClass hψ) x = Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
            (singularCochainMap ℚ ℚ 2 (coverProj hp) ψ) φ}
  have hIA : I ≤ A := Submodule.span_le.2 fun x hx => hx.1
  have hI : ∀ x ∈ I, ∀ y ∈ A, q y = 0 → B y x = 0 := fun x hx y hy hy0 => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨-, -, φ, hφ, h⟩ := hx
      obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
      rw [h ψ hψ hy.2]
      refine Oriented.cupPairing_eq_zero_of_mem_coboundariesOn
        (hO.pullback (isLocalHomeomorph_coverProj hp hU₀)) isOpen_univ (show 2 + 2 = 4 from rfl)
        ?_ hφ
      rw [coboundariesOn_univ]
      exact singularCohomologyB.mk_eq_zero_iff.1 hy0
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have hIq : ∀ x ∈ I, q x = 0 := fun x hx => by
    have : I ≤ LinearMap.ker q := Submodule.span_le.2 fun x hx => hx.2.1
    exact this hx
  -- only the classes that die on `E` are orthogonal to all of them
  have horth : ∀ x ∈ A, (∀ y ∈ I, B x y = 0) → x ∈ A ⊓ LinearMap.ker q := fun x hx h => by
    refine ⟨hx, ?_⟩
    obtain ⟨e, he⟩ := exists_forall_selfPairing_aeval hO g hgO hN hgN
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq x
    refine Oriented.cohomologyCupPairing_injective
      (hO.pullback (isLocalHomeomorph_coverProj hp hU₀)) (by decide)
      (show 2 + 2 = 4 from rfl) ?_
    rw [map_zero]
    refine LinearMap.ext fun y => ?_
    obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk y
    obtain ⟨Φ, hΦ, hΦ0, hΦ'⟩ :=
      exists_transfer_map_eq_zero hp hO hU₀ (by decide : 4 ≠ 0) (by decide : 2 ≤ 4) hφ
    let z := cocycleClass (show Φ ∈ singularCocyclesB ℚ X ℚ 2 from hΦ.2)
    have hval : ∀ (χ : singularCochain X ℚ 2) (hχ : χ ∈ singularCocyclesB ℚ X ℚ 2),
        cocycleClass hχ ∈ primitivePart N T →
          B (cocycleClass hχ) (aeval T e z) =
            Oriented.cupPairing (pullbackOrientation (coverProj hp) O) univ
              (singularCochainMap ℚ ℚ 2 (coverProj hp) χ) φ := fun χ hχ hχP =>
      ((he z).2 _ hχP).trans (hΦ' 2 rfl χ hχ).symm
    have hz : aeval T e z ∈ I := Submodule.subset_span
      ⟨⟨aeval_mem_classesIn g hgU e (classesIn_mono hU₀U 2 (mk_mem_classesIn hΦ)), (he z).1⟩,
        by rw [apply_aeval_of_comm q hq, hΦ0, map_zero], φ, hφ, hval⟩
    exact (hval ψ hψ hx.2).symm.trans (h _ hz)
  -- the translates of the transfers and the classes that die on `U`
  let I₁ : Submodule ℚ (singularCohomologyB ℚ X ℚ 2) := ⨆ n : ℕ, I.map (T ^ n)
  have hTA : ∀ x ∈ A, T x ∈ A := fun x hx =>
    ⟨by simpa [T] using aeval_mem_classesIn g hgU Polynomial.X hx.1,
      apply_mem_primitivePart T (fun _ => rfl) hx.2⟩
  have hTn : ∀ n, ∀ x ∈ A, (T ^ n) x ∈ A := fun n x hx => by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact hTA _ ih
  have hI₁A : I₁ ≤ A := iSup_le fun n => by
    rintro _ ⟨x, hx, rfl⟩
    exact hTn n x (hIA hx)
  have hqn : ∀ n c, q ((T ^ n) c) =
      ((singularCohomologyB.map ℚ ℚ 2 G : Module.End ℚ _) ^ n) (q c) := fun n c => by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, hq, ih, pow_succ', Module.End.mul_apply]
  have hI₁q : I₁ ≤ LinearMap.ker q := iSup_le fun n => by
    rintro _ ⟨x, hx, rfl⟩
    show q ((T ^ n) x) = 0
    rw [hqn, hIq x hx, map_zero]
  have hTB : ∀ n x y, B ((T ^ n) x) ((T ^ n) y) = B x y := fun n x y => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
      exact (selfPairing_map hO g hgO rfl _ _).trans ih
  have hTN := map_pow_eq_one (f := (g : C(X, X))) hgN 2
  have hI₁orth : ∀ x ∈ I₁, ∀ y ∈ A, q y = 0 → B y x = 0 := fun x hx y hy hy0 => by
    suffices h : I₁ ≤ LinearMap.ker (B y) from h hx
    refine iSup_le fun n => ?_
    rintro _ ⟨x, hx, rfl⟩
    have hid : (T ^ n) ((T ^ (n * (N - 1))) y) = y := by
      rw [← Module.End.mul_apply, ← pow_add,
        show n + n * (N - 1) = N * n by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
          simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_comm n k]
          omega,
        pow_mul, hTN, one_pow, Module.End.one_apply]
    show B y ((T ^ n) x) = 0
    rw [← hid, hTB]
    exact hI x hx _ (hTn _ y hy) (by rw [hqn, hy0, map_zero])
  have hT₁ : ∀ x ∈ I₁, T x ∈ I₁ := fun x hx => by
    suffices h : I₁ ≤ I₁.comap T from h hx
    refine iSup_le fun n => ?_
    rintro _ ⟨x, hx, rfl⟩
    show T ((T ^ n) x) ∈ I₁
    rw [← Module.End.mul_apply, ← pow_succ']
    exact Submodule.mem_iSup_of_mem (n + 1) ⟨x, hx, rfl⟩
  have hIle : I ≤ I₁ := fun x hx => Submodule.mem_iSup_of_mem 0 ⟨x, hx, rfl⟩
  have hTR : ∀ x ∈ R, T x ∈ R := fun x hx => hR ▸ ⟨hTA x hx.1, fun y hy => by
    have h := hTB 1 ((T ^ (N - 1)) y) x
    rw [← Module.End.mul_apply, ← pow_add, show 1 + (N - 1) = N by omega, hTN,
      Module.End.one_apply, pow_one] at h
    show B y (T x) = 0
    rw [h, (Oriented.selfPairing_isSymm hO rfl (by decide)).eq]
    exact hRA x hx _ (hTn _ y hy)⟩
  have hrank := finrank_add_le_of_orthogonal_le B (A := A) (I := I₁ ⊔ R)
    (C := A ⊓ LinearMap.ker q) le_sup_right
    (fun x hx y hy => ((Oriented.selfPairing_isSymm hO rfl (by decide)).eq x y).trans
      (hRA y hy x hx))
    fun x hx h => horth x hx fun y hy => h y (Submodule.mem_sup_left (hIle hy))
  refine ⟨I₁ ⊔ R, sup_le hI₁A inf_le_left, fun x hx => ?_, fun x hx y hy => ?_, hR, le_sup_right,
    ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hT₁ a ha) (hTR b hb)
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.1 hy
    show B (c + d) (a + b) = 0
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      hI₁orth a ha c (hI₁A hc) (hI₁q hc), hRA d hd a (hI₁A ha), hRA d hd b hb.1,
      (Oriented.selfPairing_isSymm hO rfl (by decide)).eq c b, hRA b hb c (hI₁A hc)]
    simp
  · change finrank ℚ ↥(A ⊓ LinearMap.ker r₀) + _ + _ ≤
      _ + _ + finrank ℚ (A.map r₀) + finrank ℚ R at hdim
    change finrank ℚ ↥(A ⊓ LinearMap.ker q) ≤ _ at hk
    change _ ≤ finrank ℚ ↥(A ⊓ LinearMap.ker r₀) + _ at hk
    show finrank ℚ A + finrank ℚ R ≤ d + 2 * finrank ℚ ↥(I₁ ⊔ R)
    omega

include hp hN hG hg₀ hGp hGd in
/-- **The bound.**  `U₀ ⊆ U` are open, `U` invariant under `g`, `G` and `g₀` are `g` on `E` and
`U₀`.  If the primitive classes of `U` have no kernel on `U`, fill the primitive cohomology of
degree two of `U₀`, and those dying on `U₀` together with the primitive part of degree one of
`U₀` exceed that of degree three by at most `φ(N)`, then on the primitive classes of `U` the
signature is at most `φ(N)` in absolute value. -/
theorem natAbs_signatureOn_primitive_le (hO : IsOrientation O) (g : X ≃ₜ X)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) (hgN : ∀ x, (g : X → X)^[N] x = x)
    (hg₀g : ∀ y, (g₀ y : X) = g y) {U : Set X} (hU : IsOpen U) (hgU : g ⁻¹' U = U)
    (hU₀ : IsOpen U₀) (hU₀U : U₀ ⊆ U)
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 1)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 2)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 3)]
    (hE₀ : primitivePart N (singularCohomologyB.map ℚ ℚ 0 G) = ⊥)
    (h4 : primitivePart N (singularCohomologyB.map ℚ ℚ 4 g₀) = ⊥)
    (hinj : ∀ x ∈ classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))),
      singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U) x = 0 → x = 0)
    (hsurj : primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀) ≤
      (classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))).map
        (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀)))
    (hdim : finrank ℚ ↥(classesIn U 2 ⊓
          primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
            LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀))) +
        finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀)) ≤
      N.totient + finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 g₀))) :
    ((Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).signatureOn
      (classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))))).natAbs ≤
        N.totient := by
  let A := classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))
  have : FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ 2) :=
    Oriented.finiteDimensional_middle hO (by decide) rfl
  have hle : primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀) ≤
      A.map (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀)) := hsurj
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀)) :=
    Submodule.finiteDimensional_of_le hle
  have hR0 : A ⊓ LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => hinj x hx.1 hx.2
  obtain ⟨I, hIA, -, hI, -, -, hm⟩ := exists_isotropic_primitive hp hN hG hg₀ hGp hGd hO g hgO hgN
    hg₀g hU hgU hU₀ hU₀U hE₀ h4 (d := N.totient) (by
      have := Submodule.finrank_mono hle
      change finrank ℚ ↥(A ⊓ LinearMap.ker _) + _ + _ ≤
        _ + _ + finrank ℚ (A.map _) + finrank ℚ ↥(A ⊓ LinearMap.ker _)
      rw [hR0, finrank_bot]
      change finrank ℚ ↥(A ⊓ LinearMap.ker _) + _ ≤ _ at hdim
      omega)
  refine natAbs_signatureOn_le_of_isotropic _ (Oriented.selfPairing_isSymm hO rfl (by decide))
    (fun x hx h => hinj x hx (map_subsetInclusion_eq_zero_of_orthogonal hO g hgO hN hgN hU hgU
      hx.2 h)) hIA (fun x hx => hI hx x hx) ?_
  change finrank ℚ A + finrank ℚ ↥(A ⊓ LinearMap.ker _) ≤ _ at hm
  rw [hR0, finrank_bot, add_zero] at hm
  exact hm

omit [T2Space X] [CompactSpace X] [T2Space E] in
/-- **Duality of the degrees one and three.**  If forgetting compact supports is bijective on
the primitive parts in degree three of an oriented open manifold, the primitive parts in degrees
one and three have the same dimension. -/
theorem finrank_primitive_eq_of_forget {M : Type} [TopologicalSpace M] [T2Space M]
    {O : singularChain M 4 → M → Prop} (hO : IsOrientation O) (g : M ≃ₜ M)
    (hgO : MapsOrientation (g.symm : C(M, M)) O O) (hN : 0 < N)
    (hgN : ∀ x, (g : M → M)^[N] x = x)
    (F : Subquotient (compactSupportCocycles (univ : Set M) 3) (compactSupportCoboundaries univ 3)
      →ₗ[ℚ] singularCohomologyB ℚ M ℚ 3)
    (hF : ∀ y, F (compactSupportCohomologyMap 3 g y) =
      singularCohomologyB.map ℚ ℚ 3 (g : C(M, M)) (F y))
    (hinj : ∀ y ∈ primitivePart N (compactSupportCohomologyMap 3 g), F y = 0 → y = 0)
    (hsurj : primitivePart N (singularCohomologyB.map ℚ ℚ 3 (g : C(M, M))) ≤
      (primitivePart N (compactSupportCohomologyMap 3 g)).map F) :
    finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 (g : C(M, M)))) =
      finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 (g : C(M, M)))) := by
  have hT : (compactSupportCohomologyMap 3 g) ^ N = 1 := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨φ, hφ, rfl⟩ := Subquotient.exists_mk y
    have h : ∀ m, ∃ hm : singularCochainMap ℚ ℚ 3
        (⟨(g : M → M)^[m], g.continuous.iterate m⟩ : C(M, M)) φ ∈
          compactSupportCocycles (univ : Set M) 3,
        ((compactSupportCohomologyMap 3 g) ^ m) (Subquotient.mk hφ) = Subquotient.mk hm := by
      intro m
      induction m with
      | zero =>
        exact ⟨hφ, Subquotient.mk_congr hφ (LinearMap.congr_fun (singularCochainMap_id ℚ ℚ 3) φ).symm⟩
      | succ m ih =>
        obtain ⟨hm, he⟩ := ih
        have he' : singularCochainMap ℚ ℚ 3
            (⟨(g : M → M)^[m + 1], g.continuous.iterate (m + 1)⟩ : C(M, M)) φ =
            singularCochainMap ℚ ℚ 3 (g : C(M, M)) (singularCochainMap ℚ ℚ 3
              (⟨(g : M → M)^[m], g.continuous.iterate m⟩ : C(M, M)) φ) := by
          rw [← LinearMap.comp_apply, ← singularCochainMap_comp]
          rfl
        refine ⟨he' ▸ singularCochainMap_mem_compactSupportCocycles_univ g _ hm, ?_⟩
        rw [pow_succ', Module.End.mul_apply, he, compactSupportCohomologyMap_mk]
        exact Subquotient.mk_congr _ he'.symm
    obtain ⟨hm, he⟩ := h N
    rw [he, Module.End.one_apply]
    refine Subquotient.mk_congr hm ?_
    rw [show (⟨(g : M → M)^[N], g.continuous.iterate N⟩ : C(M, M)) = ContinuousMap.id M from
      ContinuousMap.ext hgN, singularCochainMap_id, LinearMap.id_apply]
  rw [finrank_primitivePart_eq_of_pairing hN
    (Oriented.cohomologyCupPairing hO (show 1 + 3 = 4 from rfl))
    (Oriented.cohomologyCupPairing_injective hO (by decide) rfl)
    (Oriented.cohomologyCupPairing_surjective hO (by decide) rfl)
    (map_pow_eq_one (f := (g : C(M, M))) hgN 1) hT
    (Oriented.cohomologyCupPairing_map hO rfl g hgO)]
  refine (LinearEquiv.ofBijective (F.restrict fun y hy => apply_mem_primitivePart F hF hy)
    ⟨(injective_iff_map_eq_zero _).2 fun y hy =>
      Subtype.ext (hinj y y.2 (congrArg Subtype.val hy)), fun z => ?_⟩).finrank_eq
  obtain ⟨y, hy, he⟩ := hsurj z.2
  exact ⟨⟨y, hy⟩, Subtype.ext he⟩

end CassonGordon
