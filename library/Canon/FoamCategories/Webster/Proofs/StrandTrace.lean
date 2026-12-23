/-
Traces along an added black strand, from the categorical action on the tower of `T^λ`.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.Proofs.StrandTrace
import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Relations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Scaling.ToRouquier
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.BlockModules
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Representation
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.EvaluationNaturality

/-!
# Every added strand has a trace

The modules over the product of the algebras `T^λ(ν)` carry restriction along an added black strand
and coinduction, its right adjoint, with invertible commutation. The cup and cap of the categorified
quantum group therefore make coinduction also a left adjoint of restriction. The unit at
`T^λ(ν)` is a trace, and the counit turns coinduced maps into elements that form dual bases with
generators of the restriction.

## Main results

* `FloerLinks.Webster.exists_isLeftDual`: the second adjunction, on modules of one weight.
* `FloerLinks.Webster.surjective_coind_map`: so coinduction keeps surjections.
* `FloerLinks.Webster.hasStrandTraces`: every added strand has a trace.
-/

universe u v w

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace FloerLinks.Webster

open Canon Canon.TwoKacMoody Canon.SignedIndex

variable {k : Type v} [Field k] {B : Type w} [Ring B] [Algebra k B] {I : Type u}
  {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I}
  {R : RootDatum D X} {P : KLRParameters D k} {Y : Type*} {T : Tower k B R.toGeneralized P.Q Y}

/-- `η` and `ε` make coinduction from weight `x` a left adjoint of restriction from weight `y`:
they are natural and satisfy the two zigzags. -/
structure IsLeftDual (T : Tower k B R.toGeneralized P.Q Y) (i : I) (x y : X)
    (η : ∀ N : ModuleCat.{w} B, N ⟶ (T.res i).obj ((T.coind i).obj N))
    (ε : ∀ M : ModuleCat.{w} B, (T.coind i).obj ((T.res i).obj M) ⟶ M) : Prop where
  unit_natural : ∀ {N N'}, T.HasWeight N x → T.HasWeight N' x → ∀ f : N ⟶ N',
    f ≫ η N' = η N ≫ (T.res i).map ((T.coind i).map f)
  counit_natural : ∀ {M M'}, T.HasWeight M y → T.HasWeight M' y → ∀ f : M ⟶ M',
    (T.coind i).map ((T.res i).map f) ≫ ε M' = ε M ≫ f
  triangle_coind : ∀ {N}, T.HasWeight N x →
    (T.coind i).map (η N) ≫ ε ((T.coind i).obj N) = 𝟙 _
  triangle_res : ∀ {M}, T.HasWeight M y →
    η ((T.res i).obj M) ≫ (T.res i).map (ε M) = 𝟙 _

/-- A diagram on the right followed by one on the left, around a single strand, evaluates to a
zigzag. -/
theorem eval_rightZigzag {C : Type*} [Category C] [Preadditive C] [Linear k C]
    (A : TwoKacMoody.Action k C I) (M : C) {x z x' : X} (s t : SignedIndex I)
    {deg : X → TwoKacMoody.Generator I → ℤ}
    {a b : (TwoKacMoody.quiver R.toGeneralized deg).DiagramAlgebra k}
    (ha : a ∈ (TwoKacMoody.quiver R.toGeneralized deg).diagrams k [] [t, s])
    (hb : b ∈ (TwoKacMoody.quiver R.toGeneralized deg).diagrams k [s, t] [])
    (hx : x = x') (hz : x + (TwoKacMoody.quiver R.toGeneralized deg).pathWeight [s] = z) :
    A.eval R.toGeneralized deg x M [s] [s]
        ((TwoKacMoody.quiver R.toGeneralized deg).whisker k [s] [] a *
          (TwoKacMoody.quiver R.toGeneralized deg).whisker k [] [s] b) =
      (A.G s).map (A.eval R.toGeneralized deg x' M [] [t, s] a) ≫
        A.eval R.toGeneralized deg z ((A.G s).obj M) [s, t] [] b := by
  have h1 := Action.eval_whisker (A := A) (lam := x) (M := M) [s] [] ha
  have h2 := Action.eval_whisker (A := A) (lam := x) (M := M) [] [s] hb
  rw [Action.eval_congr (show x + (TwoKacMoody.quiver R.toGeneralized deg).pathWeight [] = x'
    from (add_zero x).trans hx)] at h1
  rw [Action.eval_congr hz] at h2
  have ha' := GradedTwoQuiver.whisker_mem_diagrams [s] [] ha
  have hb' := GradedTwoQuiver.whisker_mem_diagrams [] [s] hb
  simp only [List.nil_append, List.append_nil, List.cons_append] at ha' hb' h1 h2
  rw [Action.eval_mul ha' hb', h1, h2]
  simp [Action.pathMap]
  rfl

/-- A diagram on the left followed by one on the right, around a single strand, evaluates to the
other zigzag. -/
theorem eval_leftZigzag {C : Type*} [Category C] [Preadditive C] [Linear k C]
    (A : TwoKacMoody.Action k C I) (M : C) {x z : X} (s t : SignedIndex I)
    {deg : X → TwoKacMoody.Generator I → ℤ}
    {a b : (TwoKacMoody.quiver R.toGeneralized deg).DiagramAlgebra k}
    (ha : a ∈ (TwoKacMoody.quiver R.toGeneralized deg).diagrams k [] [s, t])
    (hb : b ∈ (TwoKacMoody.quiver R.toGeneralized deg).diagrams k [t, s] [])
    (hz : x + (TwoKacMoody.quiver R.toGeneralized deg).pathWeight [s] = z) :
    A.eval R.toGeneralized deg x M [s] [s]
        ((TwoKacMoody.quiver R.toGeneralized deg).whisker k [] [s] a *
          (TwoKacMoody.quiver R.toGeneralized deg).whisker k [s] [] b) =
      A.eval R.toGeneralized deg z ((A.G s).obj M) [] [s, t] a ≫
        (A.G s).map (A.eval R.toGeneralized deg x M [t, s] [] b) := by
  have h1 := Action.eval_whisker (A := A) (lam := x) (M := M) [] [s] ha
  have h2 := Action.eval_whisker (A := A) (lam := x) (M := M) [s] [] hb
  rw [Action.eval_congr hz] at h1
  rw [Action.eval_congr (show x + (TwoKacMoody.quiver R.toGeneralized deg).pathWeight [] = x
    from add_zero x)] at h2
  have ha' := GradedTwoQuiver.whisker_mem_diagrams [] [s] ha
  have hb' := GradedTwoQuiver.whisker_mem_diagrams [s] [] hb
  simp only [List.nil_append, List.append_nil, List.cons_append] at ha' hb' h1 h2
  rw [Action.eval_mul ha' hb', h1, h2]
  simp [Action.pathMap]
  rfl

/-- In a representation the cup and cap of the categorified quantum group make coinduction a left
adjoint of restriction. -/
theorem exists_isLeftDual (C : CategorifiedQuantumGroup.BubbleParameters R P)
    (hA : T.action.IsRepresentation R.toGeneralized P.Q T.HasWeight) (i : I) {x y : X}
    (hy : y = x - R.root i) :
    ∃ η ε, IsLeftDual T i x y η ε := by
  let q := CategorifiedQuantumGroup.quiver R
  let F := CategorifiedQuantumGroup.toRouquierScaled C
  have hF := CategorifiedQuantumGroup.respects_toRouquierScaled C
  let a := F.onDiagrams x (q.slice k [] (.cup (pos i)) [])
  let b := F.onDiagrams y (q.slice k [] (.cap (neg i)) [])
  have ha' : q.slice k [] (.cup (pos i)) [] ∈ q.diagrams k [] [pos i, neg i] :=
    GradedTwoQuiver.slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have hb' : q.slice k [] (.cap (neg i)) [] ∈ q.diagrams k [neg i, pos i] [] :=
    GradedTwoQuiver.slice_mem_diagrams_of_eq _ _ _ rfl rfl
  have ha := F.onDiagrams_mem (lam := x) ha'
  have hb := F.onDiagrams_mem (lam := y) hb'
  let η : ∀ N : ModuleCat.{w} B, N ⟶ (T.res i).obj ((T.coind i).obj N) := fun N =>
    T.action.eval R.toGeneralized (Generator.degree R) x N [] [pos i, neg i] a
  let ε : ∀ M : ModuleCat.{w} B, (T.coind i).obj ((T.res i).obj M) ⟶ M := fun M =>
    T.action.eval R.toGeneralized (Generator.degree R) y M [neg i, pos i] [] b
  have hpos : x + q.pathWeight [neg i] = y := by
    simp [q, hy, CategorifiedQuantumGroup.quiver, sub_eq_add_neg]
  have hneg : y + q.pathWeight [pos i] = x := by
    simp [q, hy, CategorifiedQuantumGroup.quiver]
  refine ⟨η, ε, fun hN hN' f => hA.eval_natural hN hN' f ha,
    fun hM hM' f => hA.eval_natural hM hM' f hb, fun {N} hN => ?_, fun {M} hM => ?_⟩
  · have hrel := hF.localRelation (x := x) (TwoPresentation.LocalRelation.given
      (CategorifiedQuantumGroup.LocalRelation.zigzagRight (R := R) (P := P) x (neg i)).relation)
    have h0 := hA.eval_relations hN hrel
    rw [map_sub, map_sub, sub_eq_zero, map_one, Action.eval_one, map_mul,
      show q.slice k [neg i] (.cup (neg i).swap) [] =
        q.whisker k [neg i] [] (q.slice k [] (.cup (pos i)) []) by
          simp [GradedTwoQuiver.whisker_slice],
      show q.slice k [] (.cap (neg i)) [neg i] =
        q.whisker k [] [neg i] (q.slice k [] (.cap (neg i)) []) by
          simp [GradedTwoQuiver.whisker_slice],
      F.onDiagrams_whisker, F.onDiagrams_whisker] at h0
    rw [show x + (CategorifiedQuantumGroup.presentation R P).quiver.pathWeight [neg i] = y
        from hpos, show x + (CategorifiedQuantumGroup.presentation R P).quiver.pathWeight [] = x
        from add_zero x] at h0
    exact (eval_rightZigzag T.action N (neg i) (pos i) ha hb rfl
      ((congrArg (x + ·) (F.pathWeight_eq _)).symm.trans hpos)).symm.trans h0
  · have hrel := hF.localRelation (x := y) (TwoPresentation.LocalRelation.given
      (CategorifiedQuantumGroup.LocalRelation.zigzagLeft (R := R) (P := P) y (pos i)).relation)
    have h0 := hA.eval_relations hM hrel
    rw [map_sub, map_sub, sub_eq_zero, map_one, Action.eval_one, map_mul,
      show q.slice k [] (.cup (pos i)) [pos i] =
        q.whisker k [] [pos i] (q.slice k [] (.cup (pos i)) []) by
          simp [GradedTwoQuiver.whisker_slice],
      show q.slice k [pos i] (.cap (pos i).swap) [] =
        q.whisker k [pos i] [] (q.slice k [] (.cap (neg i)) []) by
          simp [GradedTwoQuiver.whisker_slice],
      F.onDiagrams_whisker, F.onDiagrams_whisker] at h0
    rw [show y + (CategorifiedQuantumGroup.presentation R P).quiver.pathWeight [pos i] = x
        from hneg, show y + (CategorifiedQuantumGroup.presentation R P).quiver.pathWeight [] = y
        from add_zero y] at h0
    exact (eval_leftZigzag T.action M (pos i) (neg i) ha hb
      ((congrArg (y + ·) (F.pathWeight_eq _)).symm.trans hneg)).symm.trans h0

/-- A left adjoint keeps surjections: coinduction from weight `x` does. -/
theorem surjective_coind_map {i : I} {x y : X}
    {η : ∀ N : ModuleCat.{w} B, N ⟶ (T.res i).obj ((T.coind i).obj N)}
    {ε : ∀ M : ModuleCat.{w} B, (T.coind i).obj ((T.res i).obj M) ⟶ M}
    (h : IsLeftDual T i x y η ε) {N N' : ModuleCat.{w} B} (hN : T.HasWeight N x)
    (hN' : T.HasWeight N' x) (hFN' : T.HasWeight ((T.coind i).obj N') y) (π : N ⟶ N')
    (hπ : Function.Surjective π.hom) : Function.Surjective ((T.coind i).map π).hom := by
  let L := LinearMap.range ((T.coind i).map π).hom
  let g : (T.coind i).obj N' ⟶ ModuleCat.of B ((T.coind i).obj N' ⧸ L) := ModuleCat.ofHom L.mkQ
  obtain ⟨z, hz, hzblock⟩ := hFN'
  have hQ : T.HasWeight (ModuleCat.of B ((T.coind i).obj N' ⧸ L)) y :=
    ⟨z, hz, fun m => Submodule.Quotient.induction_on (p := L)
      (C := fun m => T.block z • m = m) m fun f =>
      congrArg L.mkQ (hzblock f)⟩
  have hzero : (T.coind i).map π ≫ g = 0 := ModuleCat.hom_ext (LinearMap.ext fun f =>
    (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _))
  have ht : η N' ≫ (T.res i).map g = 0 := by
    have h1 : π ≫ η N' ≫ (T.res i).map g = 0 := by
      rw [← Category.assoc, h.unit_natural hN hN' π, Category.assoc, ← Functor.map_comp, hzero,
        Functor.map_zero, Limits.comp_zero]
    refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
    obtain ⟨m, rfl⟩ := hπ m
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) m
  have hg : g = 0 := by
    calc g = ((T.coind i).map (η N') ≫ ε ((T.coind i).obj N')) ≫ g := by
          rw [h.triangle_coind hN', Category.id_comp]
      _ = (T.coind i).map (η N' ≫ (T.res i).map g) ≫ ε _ := by
          rw [Functor.map_comp, Category.assoc, Category.assoc,
            h.counit_natural ⟨z, hz, hzblock⟩ hQ g]
      _ = 0 := by rw [ht, Functor.map_zero, Limits.zero_comp]
  intro f
  exact LinearMap.mem_range.1 ((Submodule.Quotient.mk_eq_zero L).1
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg) f))

open Canon.TensorProductAlgebra (addStrand)
open Canon.Stendhal.Components (contentBlock blockWeight shift shift_apply_add)
open scoped Classical

section Blocks

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k) {ℓ : ℕ}
  (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- The algebra of one content as a module over the product of all contents. -/
def blockModule : ModuleCat.{max u v} (Stendhal.Components P lam) :=
  (ModuleCat.restrictScalars (Pi.evalRingHom (fun μ => TensorProductAlgebra P lam μ) ν)).obj
    (ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P lam ν))

/-- The elements of `blockModule` in the algebra of the content. -/
def blockVal : blockModule P lam ν ≃ₗ[k] TensorProductAlgebra P lam ν where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c a := algebraMap_smul (M := TensorProductAlgebra P lam ν)
    (TensorProductAlgebra P lam ν) c a

variable {P lam ν}

theorem blockVal_smul (b : Stendhal.Components P lam) (m : blockModule P lam ν) :
    blockVal P lam ν (b • m) = b ν * blockVal P lam ν m :=
  rfl

/-- Right multiplication on `blockModule`. -/
def blockRight (a : TensorProductAlgebra P lam ν) : blockModule P lam ν ⟶ blockModule P lam ν :=
  ModuleCat.ofHom (X := blockModule P lam ν) (Y := blockModule P lam ν)
    { toFun := fun m => (blockVal P lam ν).symm (blockVal P lam ν m * a)
      map_add' := fun m m' => by simp [add_mul]
      map_smul' := fun b m => (blockVal P lam ν).injective (mul_assoc (b ν) _ a) }

theorem blockVal_blockRight (a : TensorProductAlgebra P lam ν) (m : blockModule P lam ν) :
    blockVal P lam ν ((blockRight a).hom m) = blockVal P lam ν m * a :=
  rfl

theorem mul_single_component (b : Stendhal.Components P lam) (z : TensorProductAlgebra P lam ν) :
    b * Pi.single ν z = Pi.single ν (b ν * z) :=
  funext fun κ => by rcases eq_or_ne κ ν with rfl | h <;> simp [*]

theorem single_component_mul (b : Stendhal.Components P lam) (z : TensorProductAlgebra P lam ν) :
    Pi.single ν z * b = Pi.single ν (z * b ν) :=
  funext fun κ => by rcases eq_or_ne κ ν with rfl | h <;> simp [*]

/-- A strand added to one component lands in one component. -/
theorem shift_single_component (i : I) (a : TensorProductAlgebra P lam ν) :
    shift P lam i (Pi.single ν a) = Pi.single (ν + Finsupp.single i 1) (addStrand ν P lam i a) := by
  refine Stendhal.Components.ext_shift (i := i) (fun κ hκ => ?_) fun κ => ?_
  · rw [Stendhal.Components.shift_apply_eq_zero hκ, Pi.single_eq_of_ne]
    rintro rfl
    simp at hκ
  · rw [shift_apply_add]
    rcases eq_or_ne κ ν with rfl | hκ
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hκ, map_zero, Pi.single_eq_of_ne fun e => hκ (add_right_cancel e)]

end Blocks

/-- Every added strand has a trace: the unit and counit of the second adjunction of restriction
and coinduction, at the algebras of the two contents, give it and its dual bases. -/
theorem hasStrandTraces {I : Type u} [Finite I] {D : CartanDatum I} {k : Type v} [Field k]
    (P : KLRParameters D k) : HasStrandTraces P := by
  intro ℓ lam ν i
  have : Fintype I := Fintype.ofFinite I
  let R : RootDatum D ((I → ℤ) × (I → ℤ)) :=
    { root := fun j => (fun i => D.a i j, Pi.single j 1)
      coroot := fun i => LinearMap.proj i ∘ₗ LinearMap.fst ℤ (I → ℤ) (I → ℤ)
      coroot_root := fun i j => rfl }
  let Λ : (I → ℤ) × (I → ℤ) := (fun i => ∑ m, (lam m i : ℤ), 0)
  have hroot : LinearIndependent ℤ R.root :=
    LinearIndependent.of_comp (LinearMap.snd ℤ (I → ℤ) (I → ℤ))
      (Pi.linearIndependent_single_one I ℤ)
  obtain ⟨C⟩ := CategorifiedQuantumGroup.exists_bubbleParameters (P := P) hroot
  let T := Stendhal.Components.tower P lam R Λ
  have hA : T.action.IsRepresentation R.toGeneralized P.Q T.HasWeight :=
    Stendhal.Components.isRepresentation_action R Λ fun _ => rfl
  let μ := ν + Finsupp.single i 1
  let ι := addStrand ν P lam i
  let N := blockModule P lam ν
  let M := blockModule P lam μ
  let valN := blockVal P lam ν
  let valM := blockVal P lam μ
  have hup : T.up i (contentBlock μ) = contentBlock ν := by
    ext j
    simp [T, μ, Stendhal.Components.tower, contentBlock, Finsupp.single_apply]
  let x := blockWeight R Λ (contentBlock ν)
  let y := blockWeight R Λ (contentBlock μ)
  have hy : y = x - R.root i := by
    rw [eq_sub_iff_add_eq]
    exact (T.weight_up i (contentBlock μ)).symm.trans (congrArg T.weight hup)
  obtain ⟨η, θ, h⟩ := exists_isLeftDual C hA i hy
  have hblock : ∀ (κ : I →₀ ℕ) (m : blockModule P lam κ), T.block (contentBlock κ) • m = m :=
    fun κ m => (blockVal P lam κ).injective (by
      rw [blockVal_smul]
      exact (congrArg (· * _) (if_pos rfl)).trans (one_mul _))
  have hN : T.HasWeight N x := ⟨contentBlock ν, rfl, hblock ν⟩
  have hM : T.HasWeight M y := ⟨contentBlock μ, rfl, hblock μ⟩
  have hEM : T.HasWeight ((T.res i).obj M) x := by
    have := hA.map_weight (pos i) hM
    rwa [hy, GeneralizedRootDatum.signedRoot_pos,
      show x - R.root i + R.toGeneralized.root i = x from sub_add_cancel x _] at this
  have hcoind : ∀ {L}, T.HasWeight L x → T.HasWeight ((T.coind i).obj L) y := fun hL => by
    have := hA.map_weight (neg i) hL
    rwa [GeneralizedRootDatum.signedRoot_neg, ← sub_eq_add_neg,
      show x - R.toGeneralized.root i = y from hy.symm] at this
  -- coinduced maps only see the component `μ`, and the added strand acts on the value
  have hleft : ∀ (f : T.coindSubgroup i N) a z,
      valN (f.1 (Pi.single μ (ι a * z))) = a * valN (f.1 (Pi.single μ z)) := fun f a z => by
    rw [Pi.single_mul, ← shift_single_component]
    refine (congrArg valN (f.2.2 _ _)).trans ((blockVal_smul _ _).trans ?_)
    rw [Pi.single_eq_same]
  have hlocal : ∀ (f : T.coindSubgroup i N) b, f.1 b = f.1 (Pi.single μ (b μ)) := fun f b => by
    have key : ∀ c, f.1 c = f.1 (Pi.single μ (ι 1 * c μ)) := fun c => by
      rw [← single_component_mul, ← shift_single_component]
      refine valN.injective (Eq.trans ?_ (congrArg valN (f.2.2 _ c)).symm)
      rw [blockVal_smul, Pi.single_eq_same, one_mul]
    rw [key b, key (Pi.single μ (b μ)), Pi.single_eq_same]
  -- the trace and its two linearities
  let one : N := valN.symm 1
  let ε₀ : T.coindSubgroup i N := Subtype.val ((η N).hom one)
  let ε := valN.toLinearMap ∘ₗ ε₀.1 ∘ₗ
    LinearMap.single k (fun κ => TensorProductAlgebra P lam κ) μ
  have hη : ∀ (m : N) b, (Subtype.val ((η N).hom m)).1 b =
      ε₀.1 (b * Pi.single μ (ι (valN m))) := fun m b => by
    have hm : m = (Pi.single ν (valN m) : Stendhal.Components P lam) • one :=
      valN.injective ((congrArg₂ (· * ·) (Pi.single_eq_same ν (valN m))
        (valN.apply_symm_apply 1)).trans (mul_one _)).symm
    conv_lhs => rw [hm, map_smul]
    rw [← shift_single_component]
    rfl
  have hεl : ∀ a z, ε (ι a * z) = a * ε z := fun a z => hleft ε₀ a z
  have hεr : ∀ a z, ε (z * ι a) = ε z * a := fun a z => by
    have hnat := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (h.unit_natural hN hN (blockRight a))) one
    have h1 : (blockRight a).hom one = valN.symm a :=
      valN.injective (by simp [valN, one, blockVal_blockRight])
    have h2 := congrArg (fun t : (T.res i).obj ((T.coind i).obj N) =>
      valN ((Subtype.val t).1 (Pi.single μ z))) hnat
    refine Eq.trans ?_ (h2.trans (blockVal_blockRight a _))
    show ε (z * ι a) = valN ((Subtype.val ((η N).hom ((blockRight a).hom one))).1 (Pi.single μ z))
    rw [h1, hη, ← Pi.single_mul]
    simp [ε, valN]
  -- coinduced maps as elements of the algebra
  have hfix : ∀ a, T.e i • valM.symm (ι a) = valM.symm (ι a) := fun a => valM.injective (by
    show shift P lam i 1 μ * ι a = ι a
    rw [shift_apply_add, Pi.one_apply, ← map_mul, one_mul])
  let j : N ⟶ (T.res i).obj M := ModuleCat.ofHom (X := N) (Y := T.resSubgroup i M)
    { toFun := fun a => ⟨valM.symm (ι (valN a)), hfix _⟩
      map_add' := fun a a' => Subtype.ext (by simp)
      map_smul' := fun b a => Subtype.ext (valM.injective (by
        show ι (b ν * valN a) = shift P lam i b μ * ι (valN a)
        rw [shift_apply_add, map_mul])) }
  let Θ := ((T.coind i).map j ≫ θ M).hom
  have hΘe : ∀ f, valM (Θ f) * ι 1 = valM (Θ f) := fun f => by
    have hj : j ≫ (T.res i).map (blockRight (ι 1)) = j := ModuleCat.hom_ext (LinearMap.ext fun a =>
      Subtype.ext (valM.injective (show ι (valN a) * ι 1 = ι (valN a) by rw [← map_mul, mul_one])))
    refine congrArg valM (?_ : ((T.coind i).map j ≫ θ M ≫ blockRight (ι 1)).hom f = Θ f)
    rw [← h.counit_natural hM hM, ← Functor.map_comp_assoc, hj]
  let ψ : M ⟶ (T.coind i).obj N := ModuleCat.ofHom (X := M) (Y := T.coindSubgroup i N)
    { toFun := fun z => (Pi.single μ (valM z) : Stendhal.Components P lam) • ε₀
      map_add' := fun c d => by rw [map_add, Pi.single_add, add_smul]
      map_smul' := fun b c => by
        show (Pi.single μ (b μ * valM c) : Stendhal.Components P lam) • ε₀ = _
        rw [← mul_single_component, mul_smul]
        rfl }
  have hψj : j ≫ (T.res i).map ψ = η N := ModuleCat.hom_ext (LinearMap.ext fun a =>
    Subtype.ext (Subtype.ext (LinearMap.ext fun b => (hη a b).symm)))
  have hψΘ : ∀ f, ψ.hom (Θ f) = f := fun f => by
    show ((T.coind i).map j ≫ θ M ≫ ψ).hom f = f
    rw [← h.counit_natural hM (hcoind hN) ψ, ← Functor.map_comp_assoc, hψj, h.triangle_coind hN]
    rfl
  have hΘ₀ : valM (Θ ε₀) = ι 1 := by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h.unit_natural hN hEM j)) one
    have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h.triangle_res hM)) (j.hom one)
    have h3 : valM ((θ M).hom (Subtype.val ((η _).hom (j.hom one)))) = valM (j.hom one).1 :=
      congrArg (fun t : T.resSubgroup i M => valM t.1) h2
    have h4 : valM (j.hom one).1 = ι 1 := by
      show valM (valM.symm (ι (valN (valN.symm 1)))) = _
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    refine Eq.trans (congrArg valM ?_) (h3.trans h4)
    exact congrArg (fun t => (θ M).hom t) (congrArg Subtype.val h1).symm
  -- generators of the restriction and their coordinates
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' k (TensorProductAlgebra P lam μ)
  let z : Fin n → TensorProductAlgebra P lam μ := fun s => ι 1 * g (Pi.single s 1)
  let Q : ModuleCat.{max u v} (Stendhal.Components P lam) := ModuleCat.of _ (Fin n → N)
  let pr : ∀ s, Q ⟶ N := fun s =>
    ModuleCat.ofHom (X := Fin n → N) (Y := N) (LinearMap.proj (φ := fun _ => N) s)
  let π : Q ⟶ (T.res i).obj M := ∑ s, pr s ≫ j ≫ (T.res i).map (blockRight (z s))
  have hπ : ∀ c : Q, valM (π.hom c).1 = ∑ s, ι (valN (c s)) * z s := fun c => by
    simp only [π, ModuleCat.hom_sum, LinearMap.sum_apply]
    refine (congrArg valM (map_sum (AddSubgroup.subtype (T.resSubgroup i M)) _ _)).trans ?_
    rw [map_sum]
    rfl
  have hsurj : Function.Surjective π.hom := fun m => by
    obtain ⟨c, hc⟩ := hg (valM m.1)
    refine ⟨fun s => valN.symm (c s • 1), Subtype.ext (valM.injective ((hπ _).trans ?_))⟩
    have he : ι 1 * valM m.1 = valM m.1 := by
      have := congrArg valM m.2
      rw [blockVal_smul] at this
      exact (congrArg (· * valM m.1) (shift_apply_add (lam := lam) i 1 ν).symm).trans this
    calc ∑ s, ι (valN (valN.symm (c s • 1))) * z s
        = ι 1 * ∑ s, c s • g (Pi.single s 1) := by
          simp only [z, Finset.mul_sum, LinearEquiv.apply_symm_apply, map_smul, smul_mul_assoc,
            mul_smul_comm, ← mul_assoc, ← map_mul, one_mul]
      _ = valM m.1 := by
          rw [← he, ← hc]
          conv_rhs => rw [pi_eq_sum_univ' (R := k) c, map_sum]
          simp
  have hQ : T.HasWeight Q x := ⟨contentBlock ν, rfl, fun c => funext fun s => hblock ν (c s)⟩
  obtain ⟨Φ, hΦ⟩ := surjective_coind_map h hQ hEM (hcoind hEM) π hsurj
    (((T.unitNat i).app M).hom (valM.symm 1))
  let φ : Fin n → T.coindSubgroup i N := fun s => ((T.coind i).map (pr s)).hom Φ
  have hbasis : ∀ w, ι 1 * w = ∑ s, ι (valN ((φ s).1 (Pi.single μ w))) * z s := fun w => by
    refine Eq.trans ?_ ((congrArg (fun f : T.coindSubgroup i ((T.res i).obj M) =>
      valM (f.1 (Pi.single μ w)).1) hΦ).symm.trans (hπ _))
    show ι 1 * w = shift P lam i 1 μ * (Pi.single μ w : Stendhal.Components P lam) μ * 1
    rw [shift_apply_add, Pi.single_eq_same, mul_one]
    rfl
  let b : Fin n → TensorProductAlgebra P lam μ := fun s => valM (Θ (φ s))
  have hb : ∀ s w, valN ((φ s).1 (Pi.single μ w)) = ε (w * b s) := fun s w => by
    conv_lhs => rw [← hψΘ (φ s)]
    show valN (ε₀.1 (Pi.single μ w * Pi.single μ (b s))) = _
    rw [← Pi.single_mul]
    rfl
  refine ⟨ε, fun a w => ⟨hεl a w, hεr a w⟩, n, b, z, fun w hw => ?_,
    fun w hw => (Finset.sum_congr rfl fun s _ => by rw [← hb]).trans
      ((hbasis w).symm.trans hw)⟩
  -- both sides have the same pairing with the fixed part of the algebra
  have hinv : ∀ v, v * ι 1 = v → valM (Θ (ψ.hom (valM.symm v))) = v := fun v hv => by
    show valM (Θ ((Pi.single μ (valM (valM.symm v)) : Stendhal.Components P lam) • ε₀)) = v
    refine (congrArg valM (LinearMap.map_smul Θ _ ε₀)).trans ((blockVal_smul _ _).trans ?_)
    rw [LinearEquiv.apply_symm_apply, hΘ₀, Pi.single_eq_same, hv]
  set v := ∑ s, b s * ι (ε (z s * w)) with hv
  have hve : v * ι 1 = v := by
    simp only [hv, Finset.sum_mul, mul_assoc, ← map_mul, mul_one]
  refine (hinv v hve).symm.trans (Eq.trans (congrArg (fun t => valM (Θ t)) ?_) (hinv w hw))
  refine Subtype.ext (LinearMap.ext fun c => ?_)
  refine (hlocal (ψ.hom (valM.symm v)) c).trans
    (Eq.trans (valN.injective ?_) (hlocal (ψ.hom (valM.symm w)) c).symm)
  show valN (ε₀.1 (Pi.single μ (c μ) * Pi.single μ (valM (valM.symm v)))) =
    valN (ε₀.1 (Pi.single μ (c μ) * Pi.single μ (valM (valM.symm w))))
  rw [← Pi.single_mul, ← Pi.single_mul, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]
  show ε (c μ * v) = ε (c μ * w)
  calc ε (c μ * v) = ∑ s, ε (c μ * b s) * ε (z s * w) := by
        simp only [hv, Finset.mul_sum, map_sum, ← mul_assoc, hεr]
    _ = ε ((∑ s, ι (ε (c μ * b s)) * z s) * w) := by
        simp only [Finset.sum_mul, map_sum, mul_assoc, hεl]
    _ = ε (ι 1 * (c μ * w)) := by
        simp only [← hb, ← hbasis, mul_assoc]
    _ = ε (c μ * w) := by rw [hεl, one_mul]

end FloerLinks.Webster

end
