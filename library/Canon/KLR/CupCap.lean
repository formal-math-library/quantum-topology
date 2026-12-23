import Canon.KLR.StendhalDividedIdempotent
import Canon.KLR.UpperDerivedCategory
import Canon.GradedModule.LinearMaps
import Canon.Lemmas.GradedModule.SimpleQuotient
import Canon.Lemmas.GradedModule.Examples
import Canon.Lemmas.GradedModule.Shift
import Canon.Lemmas.KLR.StendhalJuxtapositionGrading
import Canon.Lemmas.KLR.TensorProductFinite
import Canon.Lemmas.KLR.TensorProductFlip
import Canon.Lemmas.KLR.DividedSequenceIdempotent
import Canon.RootSystem.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Categorified coevaluation and evaluation

Fix a Cartan datum of finite type, a reduced word of the longest element of its Weyl group and a
dominant weight `λ`, and let `λ*` be the highest weight of the dual representation. In the zero
weight block of the tensor product algebra `T^{(λ, λ*)}` Webster singles out a module `L_λ`. The
coevaluation sends a complex of graded vector spaces to the shifted complex of linear maps out
of `L_λ`, and the evaluation tensors, in the derived sense, with `L_{λ*}` over `T^{(λ*, λ)}`.

## Main definitions

* `KLR.CupCap.extremalSequence`, `KLR.CupCap.dualWeight`, `KLR.CupCap.content`: the sequence
  `i^λ`, the weight `λ*` and the black labels of the block.
* `KLR.CupCap.pairModule`: the module `L_λ`.
* `KLR.coevaluationFunctor`: the coevaluation.
* `KLR.IsEvaluationFunctor`: a functor is the evaluation.

## See more

* B. Webster, *Knot invariants and higher representation theory*, Definition 7.4.
-/

universe u v

open CategoryTheory QuantumGroup MulOpposite

namespace KLR

namespace CupCap

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ)

/-- The pairing `i · j`, measured in units of `1 / D`. -/
def form (i j : I) : ℤ := D * C.pairing i j

/-- The numbers `d i`, measured in units of `1 / D`. -/
def symmetrizer (i : I) : ℤ := D * C.d i

instance fact_form_self : Fact (∀ i, form C D i i = 2 * symmetrizer C D i) :=
  ⟨fun i => by simp only [form, symmetrizer, CartanPairing.pairing_self C i]; ring⟩

instance fact_isHomogeneous [h : Fact (IsParameterPolynomials C Q)] :
    Fact (KLRAlgebra.IsHomogeneous (form C D) Q) :=
  ⟨fun i j hij m hm => by
    have h1 := (instFactIsHomogeneousPairing C Q).out i j hij m hm
    simp only [form]
    linear_combination (D : ℤ) * h1⟩

/-- The sequence `i^λ` of the word `w = [i₁, …, i_r]` at the weight `μ`: the pairs of a letter
`i_j` and the value of `s_{i_(j-1)} ⋯ s_{i_1} μ` on its coroot. These values are not negative
along a reduced word at a dominant weight; elsewhere a negative one counts as `0`. -/
def extremalSequence : List I → (I → ℤ) → List (I × ℕ)
  | [], _ => []
  | i :: w, μ => (i, (μ i).toNat) :: extremalSequence w (C.simpleReflection i μ)

/-- The dual weight `λ* = -w₀ λ` of `lam`, read off the word `w` of `w₀`, whose first letter
acts first; the values are natural numbers, a negative one counting as `0`. -/
def dualWeight (w : List I) (lam : I → ℕ) : I → ℕ := fun j =>
  (-w.foldl (fun μ i => C.simpleReflection i μ) (fun j => (lam j : ℤ)) j).toNat

variable (w : List I) (lam mu : I → ℕ)

/-- The places of the two red strands: before and after all entries of `i^λ`. -/
def redPlaces : Fin 2 →o Fin ((extremalSequence C w fun j => (lam j : ℤ)).length + 1) :=
  ⟨![0, Fin.last _], fun p q h => by
    fin_cases p <;> fin_cases q <;> simp at h ⊢⟩

/-- The black labels of the weight `0` block that contains `L_λ`: those of `i^λ`. -/
def content : Multiset I :=
  ∑ j, KLRAlgebra.divContent (StendhalAlgebra.dividedIdem.block
    (extremalSequence C w fun j => (lam j : ℤ)) (redPlaces C w lam) j)

/-- The block of `T^{(λ, μ)}` with the labels of `i^λ`. -/
abbrev Block : Type _ := TensorProductAlgebra Q ![lam, mu] (content C w lam)

/-- The idempotent of `i^λ` between the two red strands, reflected as for left modules. -/
noncomputable def boxIdem : Block C Q w lam mu :=
  TensorProductAlgebra.flip Q ![lam, mu] (TensorProductAlgebra.mk Q ![lam, mu]
    (StendhalAlgebra.dividedIdem Q ![lam, mu] (extremalSequence C w fun j => (lam j : ℤ))
      (redPlaces C w lam)))

/-- The sum `∑ d_i m (m - 1) / 2` over the entries `i^(m)` of `i^λ`. -/
def boxShift : ℕ :=
  (((extremalSequence C w fun j => (lam j : ℤ)).map fun p => C.d p.1 * p.2.choose 2)).sum

/-- The number `2⟨λ, ρ⟩ = ∑ d_i m` over the entries `i^(m)` of `i^λ`. -/
def twoRho : ℕ := ((extremalSequence C w fun j => (lam j : ℤ)).map fun p => C.d p.1 * p.2).sum

/-- The number `2ρ^∨(λ) = ∑ m` over the entries `i^(m)` of `i^λ`. -/
def twoRhoCheck : ℕ := ((extremalSequence C w fun j => (lam j : ℤ)).map Prod.snd).sum

omit [Fintype I] in
/-- The reflected idempotent has degree `0`. -/
theorem boxIdem_mem_grading :
    boxIdem C Q w lam mu ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q
      ![lam, mu] (content C w lam) 0 :=
  TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D)
    (fun i j => by simp only [form, CartanDatum.pairing, C.symm i j])
    (Submodule.mem_map_of_mem (StendhalAlgebra.ofTensorKLR_tprod_mem_grading Q _ _ _
      (fact_form_self C D).out _ _ fun _ => KLRAlgebra.dividedSeqIdem_mem_grading Q _ _))

variable [Fact (IsParameterPolynomials C Q)]

/-- The elements killed in `L_λ`: the complement of the box, and the diagrams from the box
through a triple with a black strand on the right of the second red strand. -/
def killed : Set (GradedModuleCatB.regular
    (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu] (content C w lam))) :=
  {(1 - boxIdem C Q w lam mu : Block C Q w lam mu)} ∪
    {z | ∃ s : StendhalTriple ![lam, mu] (content C w lam),
      (s.kappa 1 : ℕ) < Multiset.card (content C w lam) ∧ ∃ n, ∃ y ∈
        TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
          (content C w lam) n,
        z = (TensorProductAlgebra.idem Q ![lam, mu] s * y * boxIdem C Q w lam mu :
          Block C Q w lam mu)}

omit [Fintype I] in
/-- The elements killed in `L_λ` are homogeneous. -/
theorem exists_deg_of_mem_killed : ∀ z ∈ killed C Q D w lam mu, ∃ n, z ∈ (GradedModuleCatB.regular
    (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
      (content C w lam))).deg n := by
  rintro z (rfl | ⟨s, -, n, y, hy, rfl⟩)
  · exact ⟨0, Submodule.sub_mem _ (TensorProductAlgebra.one_mem_grading Q _ _ _)
      (boxIdem_mem_grading C Q D w lam mu)⟩
  · exact ⟨0 + n + 0, TensorProductAlgebra.mul_mem_grading Q _ _ _
      (TensorProductAlgebra.mul_mem_grading Q _ _ _ (Submodule.mem_map_of_mem
        (StendhalAlgebra.idem_mem_grading Q _ _ _ s)) hy) (boxIdem_mem_grading C Q D w lam mu)⟩

/-- Webster's module `L_λ` of `T^{(λ, μ)}`, for `μ = λ*`, as a left module: the quotient of
`T e`, for the box idempotent `e`, by the diagrams that factor through a triple with a black
strand on the right of the second red strand. It is generated by the class of `1`, which stands
for `e`, in degree `-∑ d_i m (m - 1) / 2`.

See more: webster-knot-invariants-higher-rep p.71
Convention: the left module got by reflection from L_λ of Lemma 7.3, with generator in degree −D ∑ d_i m(m−1)/2 over the entries i^(m), as for divided-power projectives, in units of 1/D; defaults by the same formula: any word w, weights λ and μ, D and type, negative exponents read as 0. -/
noncomputable def pairModule : GradedModuleCatB
    (TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu] (content C w lam)) :=
  (GradedModuleCatB.quotObj _ (GradedModuleCatB.isHomogeneous_span
    (exists_deg_of_mem_killed C Q D w lam mu)))⟦-(D * boxShift C w lam : ℤ)⟧

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The degree preserving reflection of the block, as a map to the opposite algebra. -/
theorem unop_flipHom_mem_grading (n : ℤ) (a : Block C Q w lam mu)
    (ha : a ∈ TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
      (content C w lam) n) :
    unop (TensorProductAlgebra.flipHom Q ![lam, mu] a) ∈
      TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
        (content C w lam) n :=
  TensorProductAlgebra.flip_mem_grading Q _ (form C D) (symmetrizer C D)
    (fun i j => by simp only [form, CartanDatum.pairing, C.symm i j]) ha

/-- The category of the graded vector spaces with degrees in units of `1 / D`: the modules over
the algebra of the empty sequence of red strands. -/
abbrev EmptyMod : Type _ :=
  TensorProductAlgebra.FMod (form C D) (symmetrizer C D) Q (Fin.elim0 : Fin 0 → I → ℕ) 0

omit [Fintype I] in
/-- The module `L_λ` is finite-dimensional, as the blocks of `T^λ` are. -/
instance finite_pairModule : Module.Finite k
    (RestrictScalars k (Block C Q w lam mu) (pairModule C Q D w lam mu)) :=
  haveI : Module.Finite k (Block C Q w lam mu) :=
    TensorProductAlgebra.finite_of_parameters (Fact.out : IsParameterPolynomials C Q) _ _
  Module.Finite.of_surjective
    ({ toFun := fun x : Block C Q w lam mu =>
        (RestrictScalars.addEquiv k (Block C Q w lam mu) (pairModule C Q D w lam mu)).symm
          ((Submodule.mkQ (Submodule.span (Block C Q w lam mu)
          (killed C Q D w lam mu : Set (Block C Q w lam mu)))) x)
       map_add' := fun _ _ => rfl
       map_smul' := fun (r : k) (x : Block C Q w lam mu) => by
         show (Submodule.mkQ (Submodule.span (Block C Q w lam mu)
          (killed C Q D w lam mu : Set (Block C Q w lam mu)))) (r • x) =
           algebraMap k (Block C Q w lam mu) r • (Submodule.mkQ (Submodule.span (Block C Q w lam mu)
          (killed C Q D w lam mu : Set (Block C Q w lam mu)))) x
         rw [Algebra.smul_def]
         exact (Submodule.mkQ (Submodule.span (Block C Q w lam mu)
          (killed C Q D w lam mu : Set (Block C Q w lam mu)))).map_smul
            (algebraMap k (Block C Q w lam mu) r) x } :
      Block C Q w lam mu →ₗ[k]
        RestrictScalars k (Block C Q w lam mu) (pairModule C Q D w lam mu))
    fun z => Submodule.mkQ_surjective _ z

instance forget_additive {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) :
    (TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls ν).Additive where
  map_add := rfl

/-- The complexes of `C↑` with degrees in units of `1 / D`: for some integers `M` and `N` the
degree `j` of the term `i`, the degree `j / D` of the source, is zero whenever `N ≤ i` or
`i + j / D ≤ M / D`. -/
def scaledComplexes {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) :
    ObjectProperty
      (CochainComplex (TensorProductAlgebra.FMod (form C D) (symmetrizer C D) Q ls ν) ℤ) :=
  fun K => ∃ M N : ℤ, ∀ i j : ℤ, N ≤ i ∨ D * i + j ≤ M → (K.X i).obj.deg j = ⊥

/-- The quasi-isomorphisms between these complexes, read after forgetting the gradings. -/
noncomputable def scaledQuasiIso {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) :
    MorphismProperty (scaledComplexes C Q D ls ν).FullSubcategory := fun _ _ f =>
  QuasiIso (((TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q ls
    ν).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)

/-- The derived category `V_{1/D}` of a block, with degrees in units of `1 / D`. -/
abbrev ScaledDerivedCategory {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I) : Type _ :=
  (scaledQuasiIso C Q D ls ν).Localization

/-- `Hom_k(L_λ, -)(a)` on graded vector spaces, with `M(a)_j = M_{j+a}`. -/
noncomputable def homFunctor (a : ℤ) : EmptyMod C Q D ⥤
    TensorProductAlgebra.FMod (form C D) (symmetrizer C D) Q ![lam, mu] (content C w lam) :=
  GradedModuleCatB.linearMapsFunctor (TensorProductAlgebra.flipHom Q ![lam, mu])
      (unop_flipHom_mem_grading C Q D w lam mu) (pairModule C Q D w lam mu) ⋙
    GradedModuleCatB.finiteShift (-a)

instance homFunctor.additive (a : ℤ) : (homFunctor C Q D w lam mu a).Additive where
  map_add {_ _ _ _} := rfl


omit [Fintype I] in
/-- A degree of `Hom_k(L_λ, M)(a)` is zero when the degrees of `M` that it meets are. -/
theorem homFunctor_obj_deg_eq_bot {S : Finset ℤ}
    (hS : ∀ x : pairModule C Q D w lam mu,
      ∑ n ∈ S, GradedModule.component (pairModule C Q D w lam mu).isInternal n x = x)
    (M : EmptyMod C Q D) (a j : ℤ) (h : ∀ n ∈ S, M.obj.deg (n + (j + a)) = ⊥) :
    ((homFunctor C Q D w lam mu a).obj M).obj.deg j = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun f hf => ?_
  refine Subtype.ext (AddMonoidHom.ext fun x => ?_)
  refine Eq.trans ?_ (AddMonoidHom.zero_apply x).symm
  rw [← hS x, map_sum]
  refine Finset.sum_eq_zero fun n hn => (AddSubgroup.eq_bot_iff_forall _).1 (h n hn) _ ?_
  have h1 := hf n _ (GradedModule.component_mem (pairModule C Q D w lam mu).isInternal n x)
  rwa [sub_neg_eq_add] at h1

/-- The complex of linear maps out of `L_λ`, shifted by `(a)` and `[t]`. -/
noncomputable def homComplex (a t : ℤ) :
    (scaledComplexes C Q D
      (Fin.elim0 : Fin 0 → I → ℕ) 0).FullSubcategory ⥤
    (scaledComplexes C Q D ![lam, mu]
      (content C w lam)).FullSubcategory :=
  ObjectProperty.lift _
    ((scaledComplexes C Q D _ _).ι ⋙
      shiftFunctor (CochainComplex (EmptyMod C Q D) ℤ) t ⋙
      (homFunctor C Q D w lam mu a).mapHomologicalComplex (ComplexShape.up ℤ))
    fun K => by
      obtain ⟨M, N, hMN⟩ := K.property
      obtain ⟨S, hS⟩ := GradedModuleCatB.exists_degree_bound (pairModule C Q D w lam mu)
      obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ n ∈ S, n ≤ B := S.bddAbove
      refine ⟨M - D * t - a - B, N - t, fun i j hij => ?_⟩
      refine homFunctor_obj_deg_eq_bot C Q D w lam mu hS
        (K.obj.X (i + t)) a j fun n hn => hMN _ _ ?_
      have := hB n hn
      rw [mul_add]
      omega

omit [Fintype I] in
/-- The complex of linear maps out of `L_λ` sends quasi-isomorphisms to quasi-isomorphisms. -/
theorem homComplex_map_mem_scaledQuasiIso (a t : ℤ)
    {K K' : (scaledComplexes C Q D (Fin.elim0 : Fin 0 → I → ℕ) 0).FullSubcategory} (f : K ⟶ K')
    (hf : scaledQuasiIso C Q D _ _ f) :
    scaledQuasiIso C Q D ![lam, mu] _
      ((homComplex C Q D w lam mu a t).map f) := by
  let φ := TensorProductAlgebra.FMod.forget (form C D) (symmetrizer C D) Q
    (Fin.elim0 : Fin 0 → I → ℕ) 0
  let Φ := GradedModuleCatB.linearMapsModuleFunctor
    (A'' := TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0)
    (TensorProductAlgebra.flipHom Q ![lam, mu] (ν := content C w lam))
    (ModuleCat.of (Block C Q w lam mu) (pairModule C Q D w lam mu))
  have h1 : QuasiIso ((φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((shiftFunctor _ t).map f.hom)) := by
    have h0 : HomologicalComplex.quasiIso _ _
        ((shiftFunctor _ t).map ((φ.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)) :=
      (MorphismProperty.IsCompatibleWithShift.iff (HomologicalComplex.quasiIso _ _) _ _).2 hf
    exact ((HomologicalComplex.quasiIso _ _).arrow_mk_iso_iff (Arrow.isoOfNatIso
      ((φ.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso _) (Arrow.mk f.hom))).2 h0
  exact HomologicalComplex.quasiIso_map_of_preservesHomology
    ((φ.mapHomologicalComplex (ComplexShape.up ℤ)).map
      ((shiftFunctor _ t).map f.hom)) Φ

/-- The derived functor of `Hom_k(L_λ, -)(a)[t]`, computed termwise. -/
noncomputable def derivedHom (a t : ℤ) :
    ScaledDerivedCategory C Q D
      (Fin.elim0 : Fin 0 → I → ℕ) 0 ⥤
    ScaledDerivedCategory C Q D
      ![lam, mu] (content C w lam) :=
  CategoryTheory.Localization.Construction.lift
    (homComplex C Q D w lam mu a t ⋙
      (scaledQuasiIso C Q D _ _).Q)
    fun _ _ f hf => CategoryTheory.Localization.inverts
      (scaledQuasiIso C Q D _ _).Q _ _
      (homComplex_map_mem_scaledQuasiIso C Q D w lam mu a t f hf)

end CupCap

variable {I : Type u} [Fintype I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) (w : List I) (lam : I → ℕ)
  [Fact (IsParameterPolynomials C Q)]

open CupCap

/-- The categorified coevaluation `𝕂^{λ,λ*}_∅ = RHom_k(L̇_λ, -)(2⟨λ, ρ⟩)[-2ρ^∨(λ)]` of a
Cartan datum of finite type, a reduced word `w` of the longest element and a dominant weight
`lam`: the functor from the derived category of graded vector spaces, with degrees in units of
`1 / D`, to that of graded modules over `T^{(λ,λ*)}`. As `k` is a field, `RHom_k` is computed
termwise by linear maps, on which the algebra acts through the reflection of diagrams.

See more: webster-knot-invariants-higher-rep p.72
See more: webster-knot-invariants-higher-rep p.72
Convention: degrees in units of 1/D, so C↑ bounds D i + j, (n) lowers by D n, [n] shifts cochain complexes; left modules by the reflection; only L_λ's weight 0 block, 0 on the others; defaults by the same formula: any w, λ, D (the source's D = det of the Cartan matrix) and type. -/
noncomputable def coevaluationFunctor :
    ScaledDerivedCategory C Q D
      (Fin.elim0 : Fin 0 → I → ℕ) 0 ⥤
    ScaledDerivedCategory C Q D
      ![lam, dualWeight C w lam] (content C w lam) :=
  derivedHom C Q D w lam (dualWeight C w lam) (D * twoRho C w lam) (-(twoRhoCheck C w lam : ℤ))

/-- A functor `E` is the categorified evaluation `𝔼^∅_{λ*,λ} = - ⊗^L L̇_{λ*}` over `T^{(λ*,λ)}`
of a Cartan datum of finite type, a reduced word `w` of the longest element and a dominant
weight `lam`: it is left adjoint to the unshifted functor `RHom_k(L̇_{λ*}, -)`. Tensoring with a
bimodule, in the derived sense, is the left adjoint of this functor, and a left adjoint is
unique up to a unique isomorphism that respects the units.

See more: webster-knot-invariants-higher-rep p.72
Convention: the derived tensor product is named, up to canonical isomorphism, by its adjunction with RHom_k; its existence on C↑ is Webster's Theorem 5.28; sides, degrees and defaults as for coevaluationFunctor; only the weight 0 block, the functor being 0 on the others. -/
def IsEvaluationFunctor
    (E : ScaledDerivedCategory C Q D
        ![dualWeight C w lam, lam] (content C w (dualWeight C w lam)) ⥤
      ScaledDerivedCategory C Q D
        (Fin.elim0 : Fin 0 → I → ℕ) 0) : Prop :=
  Nonempty (E ⊣ derivedHom C Q D w (dualWeight C w lam) lam 0 0)

end KLR
