import Canon.AlgebraicGeometry.RanSpace.Contractibility
import Mathlib.Algebra.Polynomial.AlgebraMap

universe u

open CategoryTheory Limits Polynomial

namespace AlgebraicGeometry.CommFactorizationAlgebra.Sanity
variable {k : Type u} [Field k] {P : Type u} [DecidableEq P]

variable (k) in
/-- `H^•(B𝔾_m) = k[t]` (grading forgotten). -/
noncomputable abbrev cohBGm : CommAlgCat.{u} k := CommAlgCat.of k k[X]

variable (k) in
/-- The restriction along the unit point `pt → B𝔾_m`: `t ↦ 0`. -/
noncomputable abbrev unitPoint : cohBGm k ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (Polynomial.aeval (0 : k))

variable (k) in
/-- The inclusion of the factor at `x ∈ S` into `A_S = ⨂_{x ∈ S} k[t]`. -/
noncomputable abbrev incl (S : Finset P) (x : S) :
    cohBGm k ⟶ (factorizationEnvelopeObj fun _ : P => cohBGm k).toFunctor.obj S :=
  Sigma.ι (fun _ : S => cohBGm k) x

/-- Test (`G = 𝔾_m`): the product `∏_{x ∈ S} t_x` of the generators at all points of `S` lies
in `Ā_S`.
Catalogue: rt-con-factorization-algebra-augmentation-ideal-cohomology-bg. -/
theorem prod_X_mem_pullbackAugmentationIdeal (S : Finset P) :
    (∏ x ∈ S.attach, (incl k S x).hom X) ∈ pullbackAugmentationIdeal P (unitPoint k) S := by
  refine Ideal.prod_mem_prod fun x _ => ?_
  have e : Sigma.ι (fun _ : ({x.1} : Finset P) => cohBGm k) ⟨x.1, Finset.mem_singleton_self _⟩ ≫
      (factorizationEnvelopeObj fun _ : P => cohBGm k).toFunctor.map
        (homOfLE (Finset.singleton_subset_iff.2 x.2)) = incl k S x := by
    simp [factorizationEnvelopeObj, incl]
  have hk : (NatTrans.app ((factorizationEnvelope k P).map fun _ => unitPoint k) {x.1}).hom
      ((Sigma.ι (fun _ : ({x.1} : Finset P) => cohBGm k)
        ⟨x.1, Finset.mem_singleton_self _⟩).hom X) = 0 := by
    have e' := congrArg (fun f => f.hom X) (Sigma.ι_map (f := fun _ : ({x.1} : Finset P) => cohBGm k)
      (g := fun _ => CommAlgCat.of k k) (fun _ => unitPoint k) ⟨x.1, Finset.mem_singleton_self _⟩)
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, CommAlgCat.hom_ofHom, aeval_X,
      map_zero] at e'
    exact e'
  have hm := Ideal.mem_map_of_mem ((factorizationEnvelopeObj fun _ : P => cohBGm k).toFunctor.map
    (homOfLE (Finset.singleton_subset_iff.2 x.2))).hom ((RingHom.mem_ker).2 hk)
  rw [← e]
  exact hm

/-- Test (`G = 𝔾_m`), non-instance: for two distinct points `x, y ∈ S` the generator `t_x`
does NOT lie in `Ā_S` (it lies in the augmentation ideal `ker ε_S` of the unital algebra).
Catalogue: rt-con-factorization-algebra-augmentation-ideal-cohomology-bg. -/
theorem X_notMem_pullbackAugmentationIdeal (S : Finset P) {x y : P} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : (incl k S ⟨x, hx⟩).hom X ∉ pullbackAugmentationIdeal P (unitPoint k) S := by
  let c : CommAlgCat.of k k ⟶ cohBGm k := CommAlgCat.ofHom (Algebra.ofId k k[X])
  let φ : (factorizationEnvelopeObj fun _ : P => cohBGm k).toFunctor.obj S ⟶ cohBGm k :=
    Sigma.desc (f := fun _ : S => cohBGm k) fun z => if z.1 = x then 𝟙 _ else unitPoint k ≫ c
  intro hmem
  have hle : pullbackAugmentationIdeal P (unitPoint k) S ≤ RingHom.ker φ.hom := by
    refine le_trans Ideal.prod_le_inf (le_trans (Finset.inf_le (Finset.mem_attach _ ⟨y, hy⟩)) ?_)
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [RingHom.mem_ker] at ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have e : (factorizationEnvelopeObj fun _ : P => cohBGm k).toFunctor.map
        (homOfLE (Finset.singleton_subset_iff.2 hy)) ≫ φ =
        NatTrans.app ((factorizationEnvelope k P).map fun _ => unitPoint k) {y} ≫
          Sigma.desc (f := fun _ : ({y} : Finset P) => CommAlgCat.of k k) fun _ => c := by
      refine Sigma.hom_ext _ _ fun b => ?_
      obtain ⟨b, hb⟩ := b
      rw [Finset.mem_singleton] at hb
      subst hb
      simp [factorizationEnvelopeObj, factorizationEnvelope, φ, Ne.symm hxy]
    refine (congrArg (fun f => f.hom a) e).trans ?_
    change (Sigma.desc (f := fun _ : ({y} : Finset P) => CommAlgCat.of k k) fun _ => c).hom
      ((NatTrans.app ((factorizationEnvelope k P).map fun _ => unitPoint k) {y}).hom a) = 0
    rw [show (NatTrans.app ((factorizationEnvelope k P).map fun _ => unitPoint k) {y}).hom a = 0
      from ha]
    exact map_zero _
  have h0 := hle hmem
  rw [RingHom.mem_ker] at h0
  have e2 : incl k S ⟨x, hx⟩ ≫ φ = 𝟙 _ := by
    simp only [φ, incl]
    erw [colimit.ι_desc]
    simp
  have h1 := congrArg (fun f => f.hom X) e2
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply, CommAlgCat.hom_id, AlgHom.id_apply] at h1
  exact X_ne_zero (h1.symm.trans h0)

/-- Degenerate case (trivial group, `H^•(B{1}) = k`, `ε = id`): `Ā_S = 0` for every non-empty `S`.
Catalogue: rt-con-factorization-algebra-augmentation-ideal-cohomology-bg. -/
theorem pullbackAugmentationIdeal_id_eq_bot (S : Finset P) (hS : S.Nonempty) :
    pullbackAugmentationIdeal P (𝟙 (CommAlgCat.of k k)) S = ⊥ := by
  obtain ⟨x, hx⟩ := hS
  have hid : NatTrans.app ((factorizationEnvelope k P).map fun _ => 𝟙 (CommAlgCat.of k k)) {x} =
      𝟙 _ := by
    refine Sigma.hom_ext _ _ fun b => ?_
    simp [factorizationEnvelope]
    rfl
  have hker : RingHom.ker (NatTrans.app ((factorizationEnvelope k P).map
      fun _ => 𝟙 (CommAlgCat.of k k)) {x}).hom = ⊥ := by
    rw [hid]
    ext a
    simp [RingHom.mem_ker]
  rw [← Ideal.zero_eq_bot]
  refine Finset.prod_eq_zero (Finset.mem_attach _ ⟨x, hx⟩) ?_
  change Ideal.map _ (RingHom.ker (NatTrans.app ((factorizationEnvelope k P).map
    fun _ => 𝟙 (CommAlgCat.of k k)) {x}).hom) = 0
  rw [hker]
  exact Ideal.map_bot.trans Ideal.zero_eq_bot.symm

/-- Degenerate case (`S = ∅`, outside `Ran X`): the convention `Ā_∅ = A_∅ = k`, for every
augmented `H`.
Catalogue: rt-con-factorization-algebra-augmentation-ideal-cohomology-bg. -/
theorem pullbackAugmentationIdeal_empty {H : CommAlgCat.{u} k} (ε : H ⟶ CommAlgCat.of k k) :
    pullbackAugmentationIdeal P ε ∅ = ⊤ := by
  simp [pullbackAugmentationIdeal, augmentationIdeal]

end AlgebraicGeometry.CommFactorizationAlgebra.Sanity
