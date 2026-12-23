/-
Classical limits of weight representations of the quantum group of a reductive group.
-/
import Canon.FockRosly.ClassicalLimit
import Canon.Lemmas.DefectTQFT.FockRosly.ClassicalOperators
import Canon.Lemmas.DefectTQFT.FockRosly.GeneratorsLift
import Canon.Lemmas.LinearAlgebraicGroup.Integration
import Canon.Lemmas.LinearAlgebraicGroup.SplitDatum
import Canon.Lie.StandardRMatrix
import Canon.QuantumGroup.HadicWeightRepBraiding

/-!
# Classical limits

Let `G` be a connected reductive group with maximal torus `T` and `κ` a form for which the Lie
algebra is a split reductive datum, and let the quantum group be that of the form dual to `κ`. The
operators of a weight representation modulo `ħ` come from a homomorphism of the Lie algebra, which
is the differential of a rational representation of `G`. Morphisms and tensor products of weight
representations go to intertwiners and tensor products of the classical limits.

## Main results

* `DefectTQFT.FockRosly.exists_chevalley_of_isChevalleyGenerators`
* `DefectTQFT.FockRosly.exists_isClassicalLimit`, `exists_classicalLimit`
* `DefectTQFT.FockRosly.classicalLimit_comp_eq`
* `DefectTQFT.FockRosly.isClassicalLimit_trivial`, `IsClassicalLimit.tensor`
-/

open PowerSeries TensorProduct LinearAlgebraicGroup QuantumGroup QuantumGroup.HadicWeightRep
  Lie.SplitReductive

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace DefectTQFT.FockRosly

attribute [local instance] LieRing.ofAssociativeRing

section Generators

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  {H : LieSubalgebra ℂ g} {κ : LinearMap.BilinForm ℂ g} {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ U}
  {ι : Type*} [Fintype ι] {α : ι → Module.Dual ℂ H}

omit [Module.Finite ℂ U] in
/-- **Chevalley generators of the roots are Chevalley generators of the datum**: their pairing
under the form is forced by the triples. -/
theorem exists_chevalley_of_isChevalleyGenerators (S : IsDatum H κ ρ) (hα : H.IsRootBase α)
    {e f : ι → g} (hef : H.IsChevalleyGenerators α e f) :
    ∃ C : Chevalley S α, C.e = e ∧ C.f = f := by
  have he : ∀ i, e i ∈ rootVectors H (α i) := fun i =>
    mem_rootVectors.2 fun x => ((hef.2.1 i).2.2 x).1
  have hf : ∀ i, f i ∈ rootVectors H (-α i) := fun i => mem_rootVectors.2 fun x => by
    rw [LinearMap.neg_apply, neg_smul]
    exact ((hef.2.1 i).2.2 x).2
  refine ⟨⟨hα, e, f, he, hf, fun i => (hef.2.1 i).2.1.e_ne_zero, fun i => ?_⟩, rfl, rfl⟩
  have h := (hef.2.1 i).2.1.lie_h_e_nsmul
  rw [S.lie_eq (he i) (hf i), smul_lie, mem_rootVectors.1 (he i), ← S.dualForm_eq, smul_smul,
    ← Nat.cast_smul_eq_nsmul ℂ] at h
  have h2 : κ (e i) (f i) * H.dualForm κ (α i) (α i) = 2 := by
    refine smul_left_injective ℂ (hef.2.1 i).2.1.e_ne_zero ?_
    simpa using h
  have h0 : H.dualForm κ (α i) (α i) ≠ 0 := fun h0 => by simp [h0] at h2
  rw [eq_div_iff h0, h2]

end Generators

section Group

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ (lieSubalgebra G T))}
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)} {κ : LinearMap.BilinForm ℂ (lieAlgebra G)}
  {S : IsDatum (lieSubalgebra G T) κ (definingHom G)}

section Limit

variable {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ Λ)] {e f : ι → lieAlgebra G} {W W' : HadicWeightRep Λ B α}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
  {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
  {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {R' : Representation ℂ G V'}
  {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}

/-- The map of a classical limit is a reduction. -/
theorem isReduction_of_isClassicalLimit (h : W.IsClassicalLimit G T e f R π) : IsReduction π :=
  ⟨h.2.1, h.2.2.1⟩

/-- The differential of a classical limit is a homomorphism of Lie algebras. -/
theorem exists_lieHom_of_isClassicalLimit (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (h : W.IsClassicalLimit G T e f R π) :
    ∃ σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V, IsDifferential G R σ ∧
      (∀ (x : lieSubalgebra G T) w, π (W.H x w) = σ (x : lieAlgebra G) (π w)) ∧
      (∀ i w, π (W.E i w) = σ (e i) (π w)) ∧ ∀ i w, π (W.F i w) = σ (f i) (π w) := by
  have := (isReduction_of_isClassicalLimit h).finite
  obtain ⟨-, -, -, hR, r, hr, hops⟩ := h
  obtain ⟨σ, hσ⟩ := hR.exists_lieHom_isDifferential hG
  exact ⟨σ, hσ, by rwa [hσ.eq_of_isClosed_zariski hG hr]⟩

/-- Intertwiners of the differentials of rational representations of a connected group intertwine
the representations. -/
theorem comp_eq_of_differential (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) [Module.Finite ℂ V']
    (hR : IsRational G R) (hR' : IsRational G R') {r : lieAlgebra G → Module.End ℂ V}
    {r' : lieAlgebra G → Module.End ℂ V'} (hd : IsDifferential G R r)
    (hd' : IsDifferential G R' r') (f₀ : V →ₗ[ℂ] V') (hf : ∀ A, f₀ ∘ₗ r A = r' A ∘ₗ f₀)
    (g : G) (v : V) : f₀ (R g v) = R' g (f₀ v) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  obtain ⟨a, ha, ha'⟩ := hR v (φ ∘ₗ f₀)
  obtain ⟨b, hb, hb'⟩ := hR' (f₀ v) φ
  let K := Subgroup.closure {h : G | ∃ (A : lieAlgebra G) (γ : ℝ → G),
    (∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ))) ∧
      γ 1 = h}
  have key : ∀ x ∈ Subgroup.closure (expUnit '' (lieAlgebra G : Set (Matrix n n ℂ))),
      ∃ hx : x ∈ G, (⟨x, hx⟩ : G) ∈ K := by
    intro x hx
    have hle : Subgroup.closure (expUnit '' (lieAlgebra G : Set (Matrix n n ℂ))) ≤
        K.map G.subtype := by
      rw [Subgroup.closure_le]
      rintro _ ⟨X, hX, rfl⟩
      obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG ⟨X, hX⟩
      exact ⟨γ 1, Subgroup.subset_closure ⟨⟨X, hX⟩, γ, hγ, rfl⟩, Units.ext (by simp [hγ])⟩
    obtain ⟨y, hy, rfl⟩ := hle hx
    exact ⟨y.2, hy⟩
  rw [map_sub, ← LinearMap.comp_apply φ f₀, ha', hb', ← Pi.sub_apply]
  refine eq_zero_of_forall_mem_closure_exp hG hconn (sub_mem ha hb) (fun x hx => ?_) g.2
  obtain ⟨hxG, hxK⟩ := key x hx
  have e := LinearMap.congr_fun (hd.comp_of_mem_closure hd' f₀ hf _ hxK) v
  simp only [LinearMap.comp_apply] at e
  change a x - b x = 0
  rw [← ha' ⟨x, hxG⟩, ← hb' ⟨x, hxG⟩, LinearMap.comp_apply, e, sub_self]

end Limit

section Form

variable [IsCartanForm ((lieSubalgebra G T).dualForm κ) α] [Fact (∀ i, α i ∈ Λ)]
  (C : Chevalley S α) {W W' : HadicWeightRep Λ ((lieSubalgebra G T).dualForm κ) α}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
  {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
  {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {R' : Representation ℂ G V'}
  {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}

omit [DecidableEq ι] [IsCartanForm ((lieSubalgebra G T).dualForm κ) α] [Fact (∀ i, α i ∈ Λ)] in
/-- The generators of the datum of a maximal torus are Chevalley generators of its base. -/
theorem isChevalleyGenerators_chevalley (hT : IsMaximalTorus G T) :
    (lieSubalgebra G T).IsChevalleyGenerators α C.e C.f := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  refine ⟨C.isBase, fun i => ?_, fun i j hij => C.lie_e_f_ne hij, eq_top_iff.2 fun A _ => ?_⟩
  · rw [(C.triple i).lie_e_f]
    exact ⟨(C.h i).2, C.triple i, fun x => ⟨mem_rootVectors.1 (C.e_mem i) x, by
      simpa using mem_rootVectors.1 (C.f_mem i) x⟩⟩
  · obtain ⟨b, hb, y, rfl⟩ := C.exists_add_eq (isWeightFamily_torusWeight hP hT.1.1 C) A
    refine add_mem (LieSubalgebra.lieSpan_mono (Set.union_subset_union_left _
      Set.subset_union_right) hb) (LieSubalgebra.subset_lieSpan (.inl (.inl y.2)))

omit [DecidableEq ι] [Fact (∀ i, α i ∈ Λ)] in
/-- The datum of a maximal torus gives the data of a quantum group of the group. -/
theorem isGroupData_chevalley (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T) :
    IsGroupData G T ((lieSubalgebra G T).dualForm κ) α C.e C.f := by
  refine ⟨hG, hconn, hT, isChevalleyGenerators_chevalley C hT, fun i h hh l => ?_⟩
  obtain rfl : h = C.h i := Subtype.ext (hh.trans (C.triple i).lie_e_f)
  rw [C.apply_h_eq, S.dualForm_comm l (α i),
    mul_div_cancel₀ _ (C.length_ne_zero i)]

/-- **A reduction of a weight representation is a classical limit for some representation of the
group.** -/
theorem exists_isClassicalLimit (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (hΛ : Λ ≤ characterLattice G T) (hπ : IsReduction π) :
    ∃ R : Representation ℂ G V, W.IsClassicalLimit G T C.e C.f R π := by
  have := hπ.finite
  obtain ⟨P, hP⟩ := hT.1.2.2
  obtain ⟨τ, E, F, ⟨hH, hE, hF⟩, ⟨h1, h2, h3, h4⟩, hspan⟩ := exists_classicalOperators hπ C.h
    fun i l => by
      rw [C.apply_h_eq, S.dualForm_comm l (α i), corootForm, LinearMap.smul_apply, smul_eq_mul]
      ring
  obtain ⟨σ, hσ, hσe, hσf⟩ := exists_lieHom_of_generators (C := C) ⟨h1, h2, h3, h4⟩
    (isWeightFamily_torusWeight hP hT.1.1 C)
  obtain ⟨R, hR, hd⟩ := isIntegrable_of_iSup_torusEigen hG hconn hT σ (eq_top_iff.2
    (hspan.ge.trans (iSup₂_le fun l hl => le_iSup₂_of_le l (hΛ hl) (fun v hv => by
      rw [mem_torusEigen]
      intro x
      rw [hσ]
      exact Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv x)))))
  exact ⟨R, isGroupData_chevalley C hG hconn hT, hπ.surjective,
    hπ.exists_smul_eq, hR, σ, hd, fun x w => by rw [hσ, hH],
    fun i w => by rw [hσe, hE], fun i w => by rw [hσf, hF]⟩

/-- **Every weight representation has a classical limit.** -/
theorem exists_classicalLimit (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (hΛ : Λ ≤ characterLattice G T) (W : HadicWeightRep Λ ((lieSubalgebra G T).dualForm κ) α) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (R : Representation ℂ G V)
      (π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V), W.IsClassicalLimit G T C.e C.f R π := by
  obtain ⟨V, _, _, π, hπ⟩ := exists_isReduction ℂ W.M
  obtain ⟨R, hR⟩ := exists_isClassicalLimit C hG hconn hT hΛ hπ
  exact ⟨V, _, _, R, π, hR⟩

/-- **A morphism of weight representations intertwines the classical limits**, and their
differentials. -/
theorem classicalLimit_comp_eq (hG : IsReductive G)
    (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ))) (hT : IsMaximalTorus G T)
    (h : W.IsClassicalLimit G T C.e C.f R π) (h' : W'.IsClassicalLimit G T C.e C.f R' π')
    (φ : W ⟶ W') {f₀ : V →ₗ[ℂ] V'} (hf₀ : ∀ w, f₀ (π w) = π' (φ.hom w)) :
    (∀ g v, f₀ (R g v) = R' g (f₀ v)) ∧
      ∀ {r : lieAlgebra G → Module.End ℂ V} {r' : lieAlgebra G → Module.End ℂ V'},
        IsDifferential G R r → IsDifferential G R' r' → ∀ A, f₀ ∘ₗ r A = r' A ∘ₗ f₀ := by
  obtain ⟨P, hP⟩ := hT.1.2.2
  obtain ⟨σ, hd, hH, hE, hF⟩ := exists_lieHom_of_isClassicalLimit hG.1 h
  obtain ⟨σ', hd', hH', hE', hF'⟩ := exists_lieHom_of_isClassicalLimit hG.1 h'
  have hπ := isReduction_of_isClassicalLimit h
  have hx : ∀ x : lieSubalgebra G T, f₀ ∘ₗ σ (x : lieAlgebra G) = σ' (x : lieAlgebra G) ∘ₗ f₀ :=
    fun x => hπ.hom_ext fun w => by
      simp only [LinearMap.comp_apply, ← hH, hf₀, ← hH']
      exact congrArg π' (LinearMap.congr_fun (φ.comm_H x) w)
  have key : ∀ A, f₀ ∘ₗ σ A = σ' A ∘ₗ f₀ := by
    intro A
    obtain ⟨b, hb, y, rfl⟩ := C.exists_add_eq (isWeightFamily_torusWeight hP hT.1.1 C) A
    rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx]
    congr 1
    induction hb using LieSubalgebra.lieSpan_induction with
    | mem b hb =>
      rcases hb with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine hπ.hom_ext fun w => ?_
        simp only [LinearMap.comp_apply, ← hE, hf₀, ← hE']
        exact congrArg π' (LinearMap.congr_fun (φ.comm_E i) w)
      · refine hπ.hom_ext fun w => ?_
        simp only [LinearMap.comp_apply, ← hF, hf₀, ← hF']
        exact congrArg π' (LinearMap.congr_fun (φ.comm_F i) w)
    | zero => simp
    | add _ _ _ _ e1 e2 => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, e1, e2]
    | smul c _ _ e1 => rw [map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp, e1]
    | lie a b _ _ e1 e2 =>
      refine LinearMap.ext fun v => ?_
      have e1' := LinearMap.congr_fun e1
      have e2' := LinearMap.congr_fun e2
      simp only [LinearMap.comp_apply] at e1' e2'
      simp [LieHom.map_lie, Ring.lie_def, e1', e2']
  have := (isReduction_of_isClassicalLimit h').finite
  refine ⟨comp_eq_of_differential hG.1 hconn h.2.2.2.1 h'.2.2.2.1 hd hd' f₀ key,
    fun {r r'} hr hr' => ?_⟩
  rw [hr.eq_of_isClosed_zariski hG.1 hd, hr'.eq_of_isClosed_zariski hG.1 hd']
  exact key

end Form

section Constructions

variable {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (lieSubalgebra G T))} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ Λ)] {e f : ι → lieAlgebra G}

/-- The classical limit of the trivial representation is trivial. -/
theorem isClassicalLimit_trivial (hdata : IsGroupData G T B α e f) :
    ∃ π : (trivial Λ B α).M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] ℂ,
      (∀ s, π s = constantCoeff s) ∧
        (trivial Λ B α).IsClassicalLimit G T e f (Representation.trivial ℂ G ℂ) π := by
  refine ⟨{ toFun := fun s : ℂ⟦X⟧ => constantCoeff s
            map_add' := map_add _
            map_smul' := fun a b => map_mul constantCoeff a b }, fun _ => rfl, hdata,
    fun c => ⟨C c, constantCoeff_C c⟩,
    fun (w : ℂ⟦X⟧) hw => ?_, isRational_trivial G, fun _ => 0, isDifferential_trivial G,
    fun x w => map_zero _, fun i w => map_zero _, fun i w => map_zero _⟩
  obtain ⟨w', hw'⟩ := PowerSeries.X_dvd_iff.2 (show constantCoeff w = 0 from hw)
  exact ⟨w', hw'⟩

/-- **The tensor product of classical limits is the classical limit of the tensor product.** -/
theorem IsClassicalLimit.tensor {W W' : HadicWeightRep Λ B α} {V V' : Type*} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {R : Representation ℂ G V}
    {R' : Representation ℂ G V'} {π : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
    {π' : W'.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'} (h : W.IsClassicalLimit G T e f R π)
    (h' : W'.IsClassicalLimit G T e f R' π') :
    (tensorObj W W').IsClassicalLimit G T e f (R.tprod R') (TensorProduct.map π π') := by
  have := (isReduction_of_isClassicalLimit h).finite
  have := (isReduction_of_isClassicalLimit h').finite
  have hπ := (isReduction_of_isClassicalLimit h).tensor (isReduction_of_isClassicalLimit h')
  obtain ⟨hdata, -, -, hR, r, hr, hH, hE, hF⟩ := h
  obtain ⟨-, -, -, hR', r', hr', hH', hE', hF'⟩ := h'
  have key : ∀ (T : Module.End ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M)) (A : Module.End ℂ (V ⊗[ℂ] V')),
      (∀ a b, TensorProduct.map π π' (T (a ⊗ₜ b)) = A (π a ⊗ₜ π' b)) →
        ∀ z, TensorProduct.map π π' (T z) = A (TensorProduct.map π π' z) := fun T A hTA z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' e1 e2 => simp only [map_add, e1, e2]
    | tmul a b => rw [hTA, TensorProduct.map_tmul]
  exact ⟨hdata, hπ.surjective, hπ.exists_smul_eq, isRational_tprod G hR hR', _,
    isDifferential_tprod G hr hr',
    fun x => key (tensorH W W' x) ((r x).rTensor V' + (r' x).lTensor V)
      fun a b => by simp [tensorH_apply, hH, hH'],
    fun i => key (tensorE W W' i) ((r (e i)).rTensor V' + (r' (e i)).lTensor V)
      fun a b => by simp [tensorE, hE, hE', map_K],
    fun i => key (tensorF W W' i) ((r (f i)).rTensor V' + (r' (f i)).lTensor V)
      fun a b => by simp [tensorF, hF, hF', map_K]⟩

end Constructions

end Group

end DefectTQFT.FockRosly
