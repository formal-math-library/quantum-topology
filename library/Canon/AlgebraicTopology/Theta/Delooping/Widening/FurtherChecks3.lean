import Canon.AlgebraicTopology.Theta.Delooping
import Canon.Topology.Category.DeltaGenerated.Quillen.Basepoint
import Canon.Topology.Category.DeltaGenerated.Quillen.Cube

universe u

namespace CategoryTheory.Theta.DeloopingFurtherChecks

open CategoryTheory Opposite Topology unitInterval DeltaGeneratedQuillen

variable {n : ℕ}

/-- A continuous map from a Delta-generated space into `B` stays continuous into the
Delta-generated coreflection of `B`. -/
theorem continuous_toDeltaGenerated {Z : Type*} {B : Type u} [TopologicalSpace Z]
    [DeltaGeneratedSpace Z]
    [TopologicalSpace B] {g : Z → B} (hg : Continuous g) :
    Continuous (X := Z) (Y := TopCat.toDeltaGenerated.obj (TopCat.of B)) g :=
  (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := fun n ↦ Fin n → ℝ) g).2 hg

/-- A map `f : A → B` with a retraction `r` and a homotopy `H` from the identity of `B` to
`f ∘ r` that keeps every point `f a` fixed (a strong deformation retraction onto the image of
`f`) is a weak homotopy equivalence after the Delta-generated coreflection. -/
theorem weq_of_deformationRetract {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (r : C(B, A)) (hrf : ∀ a, r (f a) = a) (H : C(I × B, B))
    (h0 : ∀ b, H (0, b) = b) (h1 : ∀ b, H (1, b) = f (r b))
    (hfix : ∀ t a, H (t, f a) = f a) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (TopCat.ofHom f)) := by
  let F := (TopCat.toDeltaGenerated.map (TopCat.ofHom f)).hom.hom
  let R := (TopCat.toDeltaGenerated.map (TopCat.ofHom r)).hom.hom
  have hRF : R.comp F = ContinuousMap.id _ := ContinuousMap.ext hrf
  show IsPiBijective F
  refine ⟨⟨fun c c' h => ?_, fun c => ?_⟩, fun k a => ⟨fun c c' h => ?_, fun c => ?_⟩⟩
  · have e : ∀ c, pi0Map R (pi0Map F c) = c := fun c => by
      rw [← Function.comp_apply (f := pi0Map R), pi0Map_comp, hRF, pi0Map_id]
      rfl
    rw [← e c, ← e c', h]
  · obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective c
    refine ⟨ZerothHomotopy.mk (R b), ?_⟩
    rw [pi0Map_mk]
    exact ZerothHomotopy.sound
      { toFun := fun t => H (σ t, b)
        continuous_toFun := continuous_toDeltaGenerated (Z := I) (B := B)
          (g := fun t => H (σ t, b)) (H.continuous.comp (continuous_symm.prodMk continuous_const))
        source' := by simp only [symm_zero]; exact h1 b
        target' := by simp only [symm_one]; exact h0 b }
  · have e : piMap R (x := F a) (hrf a) k ∘ piMap F (x := a) rfl k = id := by
      rw [piMap_comp F R rfl (hrf a) (hrf a) k,
        piMap_congr hRF (hrf a) (show ContinuousMap.id _ a = a from rfl) k]
      exact piMap_id a _ k
    exact (congrFun e c).symm.trans
      ((congrArg (piMap R (x := F a) (hrf a) k) h).trans (congrFun e c'))
  · induction c using Quotient.inductionOn' with
    | h p =>
    refine ⟨piMap R (x := F a) (hrf a) k (Quotient.mk' p), ?_⟩
    show Quotient.mk' (loopMap F rfl k (loopMap R _ k p)) = Quotient.mk' p
    refine _root_.Quotient.sound ⟨?_⟩
    have hc : Continuous (Y := TopCat.toDeltaGenerated.obj (TopCat.of B))
        fun q : (I^(Fin k)) × I => H (σ q.2, p q.1) :=
      continuous_toDeltaGenerated (H.continuous.comp ((continuous_symm.comp continuous_snd).prodMk
        (WithGeneratedByTopology.continuous_equiv.comp (p.1.continuous.comp continuous_fst))))
    exact
      { toFun := fun q => H (σ q.1, p q.2)
        continuous_toFun := hc.comp continuous_swap
        map_zero_left := fun c => by simp only [symm_zero]; exact h1 (p c)
        map_one_left := fun c => by simp only [symm_one]; exact h0 (p c)
        prop' := fun t c hc => by
          change H (σ t, p c) = f (r (p c))
          rw [GenLoop.boundary p c hc]
          exact (hfix _ a).trans (congrArg f (hrf a)).symm }

/-- The point `s · (1 - t)` of the unit interval: at `t = 0` it is `s`, at `t = 1` it is `0`. -/
theorem shrink_mem (s t : I) : (s : ℝ) * (1 - (t : ℝ)) ∈ I :=
  unitInterval.mul_mem s.2 (Set.Icc.mem_iff_one_sub_mem.mp t.2)

/-- A constant presheaf of spaces on `Θ_n`, at any space `X`, is a Segal sheaf: its Segal
comparison is the inclusion of `X` as the constant paths of the free path space of `X`.
Catalogue: qt-con-groupoid-completion. -/
theorem isSegalSheaf_const (X : TopCat.{u}) :
    IsSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj X) := by
  intro sq _
  have hev : Continuous fun q : (I × C(I, X)) × I =>
      q.1.2 ⟨(q.2 : ℝ) * (1 - (q.1.1 : ℝ)), shrink_mem q.2 q.1.1⟩ :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (Continuous.subtype_mk (by fun_prop) _))
  let Φ : C(I × C(I, X), C(I, X)) := (ContinuousMap.mk _ hev).curry
  refine weq_of_deformationRetract _ ⟨fun p => p.1.2.1, by fun_prop⟩ (fun a => rfl)
    ⟨fun q => ⟨(Φ (q.1, q.2.1.1), q.2.1.2.1, q.2.1.1 (σ q.1)), ?_, ?_⟩, ?_⟩ ?_ ?_ ?_
  · exact (congrArg q.2.1.1 (Subtype.ext (by simp))).trans q.2.2.1
  · exact congrArg q.2.1.1 (Subtype.ext (by simp [coe_symm_eq]))
  · refine Continuous.subtype_mk (Continuous.prodMk
      (Φ.continuous.comp (continuous_fst.prodMk (by fun_prop))) (Continuous.prodMk (by fun_prop)
        (continuous_eval.comp (Continuous.prodMk (by fun_prop)
          (continuous_symm.comp continuous_fst))))) _
  · rintro ⟨⟨γ, a, b⟩, h0', h1'⟩
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s => congrArg γ (Subtype.ext (by simp)))
      (Prod.ext rfl ((congrArg γ symm_zero).trans h1')))
  · rintro ⟨⟨γ, a, b⟩, h0', h1'⟩
    exact Subtype.ext (Prod.ext
      (ContinuousMap.ext fun s => (congrArg γ (Subtype.ext (by simp))).trans h0')
      (Prod.ext rfl ((congrArg γ symm_one).trans h0')))
  · intro t a
    exact Subtype.ext (Prod.ext (ContinuousMap.ext fun s => rfl) rfl)

/-- The constant presheaf `(Functor.const _).obj X` of the delooping module's `constPointed`, at
any space `X`, is a univalent Segal sheaf on `Θ_n`: a Segal sheaf whose univalence comparison,
the inclusion of `X` as the constant pairs of paths out of one point, is a weak homotopy
equivalence.
Catalogue: qt-con-groupoid-completion. -/
theorem isUnivalentSegalSheaf_const (X : TopCat.{u}) :
    IsUnivalentSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj X) := by
  refine ⟨isSegalSheaf_const X, fun G _ => ?_⟩
  have hev : Continuous fun q : (I × C(I, X)) × I =>
      q.1.2 ⟨(q.2 : ℝ) * (1 - (q.1.1 : ℝ)), shrink_mem q.2 q.1.1⟩ :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (Continuous.subtype_mk (by fun_prop) _))
  let Φ : C(I × C(I, X), C(I, X)) := (ContinuousMap.mk _ hev).curry
  refine weq_of_deformationRetract _ ⟨fun p => p.1.1 none, by fun_prop⟩ (fun a => rfl)
    ⟨fun q => ⟨(fun r => Option.elim r (q.2.1.1 none) (fun b => q.2.1.2 b (σ q.1)),
      fun b => Φ (q.1, q.2.1.2 b)), fun b => ⟨?_, ?_⟩⟩, ?_⟩ ?_ ?_ ?_
  · exact (congrArg (q.2.1.2 b) (Subtype.ext (by simp))).trans (q.2.2 b).1
  · exact congrArg (q.2.1.2 b) (Subtype.ext (by simp [coe_symm_eq]))
  · refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun r => ?_)
      (continuous_pi fun b => Φ.continuous.comp (continuous_fst.prodMk (by fun_prop)))) _
    cases r with
    | none => exact (continuous_apply none).comp (by fun_prop)
    | some b => exact continuous_eval.comp (Continuous.prodMk (by fun_prop)
        (continuous_symm.comp continuous_fst))
  · rintro ⟨⟨x, γ⟩, hγ⟩
    refine Subtype.ext (Prod.ext (funext fun r => ?_)
      (funext fun b => ContinuousMap.ext fun s => congrArg (γ b) (Subtype.ext (by simp))))
    cases r with
    | none => rfl
    | some b => exact (congrArg (γ b) symm_zero).trans (hγ b).2
  · rintro ⟨⟨x, γ⟩, hγ⟩
    refine Subtype.ext (Prod.ext (funext fun r => ?_)
      (funext fun b => ContinuousMap.ext fun s =>
        (congrArg (γ b) (Subtype.ext (by simp))).trans (hγ b).1))
    cases r with
    | none => rfl
    | some b => exact (congrArg (γ b) symm_one).trans (hγ b).1
  · intro t a
    refine Subtype.ext (Prod.ext (funext fun r => ?_)
      (funext fun b => ContinuousMap.ext fun s => rfl))
    cases r <;> rfl

end CategoryTheory.Theta.DeloopingFurtherChecks
