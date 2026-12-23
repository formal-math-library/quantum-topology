import Canon.CobordismProgram.Stabilisation.Proofs.LoopClass
import Canon.CobordismProgram.Stabilisation.Proofs.PrismRetraction
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.HornRetraction
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Paths of members

The families of paths of members which end in a smaller class of families form a class of
families.  The start is a Kan fibration and the end a weak equivalence.  In particular the end
point of paths starting at a base member is a Kan fibration onto the space of families, and the
space of these paths is contractible.

## Main definitions

* `CobordismProgram.Submanifolds.FamilyClass.pathsTo`: the class of families of paths which end
  in another class, with `startHom` and `targetHom`.
* `CobordismProgram.Submanifolds.FamilyClass.paths`: the class of families of paths from a member.
* `CobordismProgram.Submanifolds.FamilyClass.endHom`: the end point.
* `CobordismProgram.Submanifolds.FamilyClass.pathsHom`: functoriality in operations.

## Main results

* `CobordismProgram.Submanifolds.FamilyClass.fibration_startHom`
* `CobordismProgram.Submanifolds.FamilyClass.isWeakEquivalence_targetHom`
* `CobordismProgram.Submanifolds.FamilyClass.fibration_endHom`
* `CobordismProgram.Submanifolds.FamilyClass.isWeakEquivalence_pathsHom`
-/

open CategoryTheory Simplicial Opposite Set HomotopicalAlgebra
open scoped unitInterval SSet.modelCategoryQuillen
open Canon (TopologicalSimplex)
open CobordismProgram.Stabilisation (InHornEnds exists_prismRetraction)

noncomputable section

namespace CobordismProgram.Submanifolds.FamilyClass

variable {M N : Type} (F : FamilyClass M) (G : FamilyClass N)

/-- The class of families of paths of members which start at the member `e`. -/
def paths (e : M) : FamilyClass (I → M) where
  IsMember {P} _ v := F.IsMember (fun p : P × I ↦ v p.1 p.2) ∧ ∀ x, v x 0 = e
  comp {P Q} _ _ v hv φ :=
    ⟨F.comp hv.1 (φ.prodMap (ContinuousMap.id _)), fun x ↦ hv.2 (φ x)⟩
  glue {P ι} _ _ _ C hC hcov hv := by
    refine ⟨F.glue (fun j ↦ Prod.fst ⁻¹' C j) (fun j ↦ (hC j).preimage continuous_fst)
      (fun p ↦ hcov p.1) fun j ↦ ?_, fun x ↦ ?_⟩
    · let φ : C((Prod.fst ⁻¹' C j : Set (P × I)), C j × I) :=
        ⟨fun p ↦ (⟨p.1.1, p.2⟩, p.1.2),
          ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
            (continuous_snd.comp continuous_subtype_val)⟩
      exact F.comp (hv j).1 φ
    · obtain ⟨j, hj⟩ := hcov x
      exact (hv j).2 ⟨x, hj⟩

/-- The end point of a path of members. -/
def endHom (e : M) : (F.paths e).space ⟶ F.space :=
  (F.paths e).pushHom F (fun γ ↦ γ 1) fun _ hv ↦
    F.comp hv.1 ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))

/-- The class of families of paths of members of `F` whose ends form families of `F'`. -/
def pathsTo (F' : FamilyClass M) : FamilyClass (I → M) where
  IsMember {P} _ v := F.IsMember (fun p : P × I ↦ v p.1 p.2) ∧ F'.IsMember fun x ↦ v x 1
  comp {P Q} _ _ v hv φ :=
    ⟨F.comp hv.1 (φ.prodMap (ContinuousMap.id _)), F'.comp hv.2 φ⟩
  glue {P ι} _ _ _ C hC hcov hv := by
    refine ⟨F.glue (fun j ↦ Prod.fst ⁻¹' C j) (fun j ↦ (hC j).preimage continuous_fst)
      (fun p ↦ hcov p.1) fun j ↦ ?_, F'.glue C hC hcov fun j ↦ (hv j).2⟩
    let φ : C((Prod.fst ⁻¹' C j : Set (P × I)), C j × I) :=
      ⟨fun p ↦ (⟨p.1.1, p.2⟩, p.1.2),
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)⟩
    exact F.comp (hv j).1 φ

/-- The start of a path of members. -/
def startHom (F' : FamilyClass M) : (F.pathsTo F').space ⟶ F.space :=
  (F.pathsTo F').pushHom F (fun γ ↦ γ 0) fun _ hv ↦
    F.comp hv.1 ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0))

/-- The end of a path of members in the smaller class. -/
def targetHom (F' : FamilyClass M) : (F.pathsTo F').space ⟶ F'.space :=
  (F.pathsTo F').pushHom F' (fun γ ↦ γ 1) fun _ hv ↦ hv.2

variable {F G}

/-- An operation on members which fixes the base member acts on families of paths. -/
def pathsHom {e : M} {e' : N} (f : M → N) (he : f e = e')
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v)) :
    (F.paths e).space ⟶ (G.paths e').space :=
  (F.paths e).pushHom (G.paths e') (fun γ ↦ f ∘ γ) fun _ hv ↦
    ⟨hf _ hv.1, fun x ↦ (congrArg f (hv.2 x)).trans he⟩

/-- The constant function at a member which is one is a family. -/
theorem isMember_const {e : M} (hbase : F.IsMember fun _ : Unit ↦ e) (P : Type)
    [TopologicalSpace P] : F.IsMember fun _ : P ↦ e :=
  F.comp hbase (ContinuousMap.const P ())

/-- The start of paths of members which end in a smaller class is a Kan fibration. -/
theorem fibration_startHom {F' : FamilyClass M}
    (hle : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F'.IsMember v → F.IsMember v) :
    Fibration (F.startHom F') := by
  classical
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {u v} sq ↦ ?_⟩
  let face : {j // j ≠ i} → (F.pathsTo F').space _⦋n⦌ := fun j ↦
    SSet.yonedaEquiv (SSet.horn.ι i j.1 j.2 ≫ u)
  let b : TopologicalSimplex (n + 1) → M := (SSet.yonedaEquiv v).1
  -- a filling of the ends of the horn
  have := F'.kanComplex_space
  obtain ⟨K, hK⟩ := SSet.KanComplex.hornFilling (u ≫ F.targetHom F')
  let c₁ : TopologicalSimplex (n + 1) → M := (SSet.yonedaEquiv K).1
  -- the faces of the horn agree, start on the given simplex and end on the filling
  have hface : ∀ (j k : {j // j ≠ i}) c d, TopologicalSimplex.map (SimplexCategory.δ j.1) c =
      TopologicalSimplex.map (SimplexCategory.δ k.1) d → (face j).1 c = (face k).1 d :=
    Canon.horn_face_agree (SSet.horn.IsCompatible.of_hom u)
      (fun x c y d ↦ x.1 c = y.1 d) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ Eq.symm)
      fun q _ x x' g g' he c ↦ congrFun (congrArg Subtype.val he) c
  have hbegin : ∀ (j : {j // j ≠ i}) c,
      (face j).1 c 0 = b (TopologicalSimplex.map (SimplexCategory.δ j.1) c) := fun j c ↦ by
    have h : (F.startHom F').app _ (face j) = F.space.δ j.1 (SSet.yonedaEquiv v) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι_assoc i j.1 j.2, ← sq.w,
        ← SSet.yonedaEquiv_comp, Category.assoc]
    exact congrFun (congrArg Subtype.val h) c
  have hend : ∀ (j : {j // j ≠ i}) c,
      (face j).1 c 1 = c₁ (TopologicalSimplex.map (SimplexCategory.δ j.1) c) := fun j c ↦ by
    have h : (F.targetHom F').app _ (face j) = F'.space.δ j.1 (SSet.yonedaEquiv K) := by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι_assoc i j.1 j.2, ← hK,
        ← SSet.yonedaEquiv_comp, Category.assoc]
    exact congrFun (congrArg Subtype.val h) c
  -- the values on the horn walls and the two ends
  let g : TopologicalSimplex (n + 1) × I → M := fun p ↦
    if h : ∃ j, j ≠ i ∧ p.1.1 j = 0 then
      (face ⟨h.choose, h.choose_spec.1⟩).1
        (TopologicalSimplex.exists_map_δ_eq _ p.1 h.choose_spec.2).choose p.2
    else if p.2 = 1 then c₁ p.1 else b p.1
  have gwall : ∀ (j : {j // j ≠ i}) c t,
      g (TopologicalSimplex.map (SimplexCategory.δ j.1) c, t) = (face j).1 c t := fun j c t ↦ by
    have h : ∃ k, k ≠ i ∧ (TopologicalSimplex.map (SimplexCategory.δ j.1) c).1 k = 0 :=
      ⟨j.1, j.2, TopologicalSimplex.map_δ_self j.1 c⟩
    exact (dif_pos h).trans (congrFun (hface ⟨h.choose, h.choose_spec.1⟩ j _ c
      (TopologicalSimplex.exists_map_δ_eq _ _ h.choose_spec.2).choose_spec) t)
  have gone : ∀ s, g (s, 1) = c₁ s := fun s ↦ by
    by_cases h : ∃ j, j ≠ i ∧ s.1 j = 0
    · obtain ⟨j, hj, h0⟩ := h
      obtain ⟨c, rfl⟩ := TopologicalSimplex.exists_map_δ_eq j s h0
      exact (gwall ⟨j, hj⟩ c 1).trans (hend ⟨j, hj⟩ c)
    · exact (dif_neg h).trans (if_pos rfl)
  have gzero : ∀ s, g (s, 0) = b s := fun s ↦ by
    by_cases h : ∃ j, j ≠ i ∧ s.1 j = 0
    · obtain ⟨j, hj, h0⟩ := h
      obtain ⟨c, rfl⟩ := TopologicalSimplex.exists_map_δ_eq j s h0
      exact (gwall ⟨j, hj⟩ c 0).trans (hbegin ⟨j, hj⟩ c)
    · exact (dif_neg h).trans (if_neg fun hh ↦ zero_ne_one (congrArg Subtype.val hh))
  obtain ⟨ρ, hmem, hfix⟩ := exists_prismRetraction i
  have hw : F.IsMember fun p ↦ g (ρ p) := by
    let C : Option (Option {j // j ≠ i}) → Set (TopologicalSimplex (n + 1) × I) := fun o ↦
      o.elim {p | (ρ p).2 = 0}
        fun o ↦ o.elim {p | (ρ p).2 = 1} fun j ↦ {p | (ρ p).1.1 j.1 = 0}
    refine F.glue C ?_ (fun p ↦ ?_) ?_
    · rintro (_ | _ | j)
      · exact isClosed_eq (continuous_snd.comp ρ.continuous) continuous_const
      · exact isClosed_eq (continuous_snd.comp ρ.continuous) continuous_const
      · exact isClosed_eq ((continuous_apply _).comp (continuous_subtype_val.comp
          (continuous_fst.comp ρ.continuous))) continuous_const
    · rcases hmem p with ⟨j, hj, h⟩ | h | h
      exacts [⟨some (some ⟨j, hj⟩), h⟩, ⟨none, h⟩, ⟨some none, h⟩]
    · rintro (_ | _ | j)
      · have h := F.comp (SSet.yonedaEquiv v).2
          ⟨fun p : C none ↦ (ρ p.1).1,
            continuous_fst.comp (ρ.continuous.comp continuous_subtype_val)⟩
        rwa [show (fun p : C none ↦ g (ρ p.1)) = b ∘ fun p : C none ↦ (ρ p.1).1 from
          funext fun p ↦ by
            rw [show ρ p.1 = ((ρ p.1).1, 0) from Prod.ext rfl p.2]
            exact gzero _]
      · have h := hle _ (F'.comp (SSet.yonedaEquiv K).2
          ⟨fun p : C (some none) ↦ (ρ p.1).1,
            continuous_fst.comp (ρ.continuous.comp continuous_subtype_val)⟩)
        rwa [show (fun p : C (some none) ↦ g (ρ p.1)) = c₁ ∘ fun p : C (some none) ↦ (ρ p.1).1 from
          funext fun p ↦ by
            rw [show ρ p.1 = ((ρ p.1).1, 1) from Prod.ext rfl p.2]
            exact gone _]
      · have hm : ∀ p : C (some (some j)),
            (fun k ↦ (ρ p.1).1.1 (j.1.succAbove k)) ∈ stdSimplex ℝ (Fin (n + 1)) := fun p ↦
          ⟨fun k ↦ (ρ p.1).1.2.1 _, by
            have h := (ρ p.1).1.2.2
            rwa [Fin.sum_univ_succAbove _ j.1, show (ρ p.1).1.1 j.1 = 0 from p.2, zero_add] at h⟩
        have hc : Continuous fun p : C (some (some j)) ↦
            fun k ↦ (ρ p.1).1.1 (j.1.succAbove k) :=
          continuous_pi fun k ↦ (continuous_apply _).comp (continuous_subtype_val.comp
            (continuous_fst.comp (ρ.continuous.comp continuous_subtype_val)))
        let φ : C(C (some (some j)), TopologicalSimplex n × I) :=
          ⟨fun p ↦ (⟨_, hm p⟩, (ρ p.1).2), (hc.subtype_mk hm).prodMk
            (continuous_snd.comp (ρ.continuous.comp continuous_subtype_val))⟩
        have h := F.comp (face j).2.1 φ
        rwa [show (fun p : C (some (some j)) ↦ g (ρ p.1)) =
          (fun q : TopologicalSimplex n × I ↦ (face j).1 q.1 q.2) ∘ φ from funext fun p ↦ by
            refine Eq.trans ?_ (gwall j (φ p).1 (φ p).2)
            refine congrArg g (Prod.ext (Subtype.ext ?_) rfl)
            rw [TopologicalSimplex.map_δ_apply]
            conv_lhs => rw [← Fin.insertNth_self_removeNth j.1 (ρ p.1).1.1,
              show (ρ p.1).1.1 j.1 = 0 from p.2]
            rfl]
  have htarget : ∀ s, g (ρ (s, 1)) = c₁ s := fun s ↦ by
    rw [hfix _ (Or.inr (Or.inr rfl))]
    exact gone s
  let τ : (F.pathsTo F').space _⦋n + 1⦌ := ⟨fun s t ↦ g (ρ (s, t)), hw, by
    rw [show (fun s ↦ g (ρ (s, (1 : I)))) = c₁ from funext htarget]
    exact (SSet.yonedaEquiv K).2⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm τ, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine SSet.horn.hom_ext' fun j hj ↦ SSet.yonedaEquiv.injective ?_
    rw [SSet.horn.ι_ι_assoc, SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    refine Subtype.ext (funext fun c ↦ funext fun t ↦ ?_)
    show g (ρ (TopologicalSimplex.map (SimplexCategory.δ j) c, t)) = _
    rw [hfix _ (Or.inl ⟨j, hj, TopologicalSimplex.map_δ_self j c⟩)]
    exact gwall ⟨j, hj⟩ c t
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Subtype.ext (funext fun s ↦ ?_)
    show g (ρ (s, 0)) = b s
    rw [hfix _ (Or.inr (Or.inl rfl))]
    exact gzero s

/-- The end of paths of members which end in a smaller class is a weak equivalence. -/
theorem isWeakEquivalence_targetHom {F' : FamilyClass M}
    (hle : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F'.IsMember v → F.IsMember v) :
    Canon.IsWeakEquivalence (F.targetHom F') := by
  let g : F'.space ⟶ (F.pathsTo F').space :=
    F'.pushHom (F.pathsTo F') (fun m _ ↦ m) fun _ hv ↦
      ⟨F.comp (hle _ hv) ContinuousMap.fst, hv⟩
  refine Canon.IsWeakEquivalence.of_homotopy_inverse _ g ?_ (SSet.RelativeMorphism.Homotopy.refl _)
  exact pushHomotopy (F := F.pathsTo F') (G := F.pathsTo F') (f := fun γ _ ↦ γ 1) (g := id)
    (fun _ hv ↦ ⟨F.comp (hle _ hv.2) ContinuousMap.fst, hv.2⟩) (fun _ hv ↦ hv)
    (fun γ a t ↦ γ (max t (σ a)))
    (fun {P} _ v hv ↦ ⟨F.comp hv.1 ⟨fun p : (P × I) × I ↦ (p.1.1, max p.2 (σ p.1.2)), by fun_prop⟩,
      by
        rw [show (fun p : P × I ↦ v p.1 (max (1 : I) (σ p.2))) = (fun x ↦ v x 1) ∘ Prod.fst from
          funext fun p ↦ congrArg (v p.1) (max_eq_left (σ p.2).2.2)]
        exact F'.comp hv.2 ContinuousMap.fst⟩)
    (fun v hv x ↦ funext fun t ↦ congrArg (v x) (by simp [unitInterval.le_one']))
    (fun v _ x ↦ funext fun t ↦ congrArg (v x) (by simp))

/-- Two operations inverse to each other on members give an isomorphism of spaces. -/
theorem isIso_pushHom (f : M → N) (g : N → M)
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v))
    (hg : ∀ {P : Type} [TopologicalSpace P] (v : P → N), G.IsMember v → F.IsMember (g ∘ v))
    (hgf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → ∀ x, g (f (v x)) = v x)
    (hfg : ∀ {P : Type} [TopologicalSpace P] (v : P → N), G.IsMember v → ∀ x, f (g (v x)) = v x) :
    IsIso (F.pushHom G f hf) := by
  refine ⟨G.pushHom F g hg, ?_, ?_⟩
  · ext L v
    exact Subtype.ext (funext fun s ↦ hgf _ v.2 s)
  · ext L v
    exact Subtype.ext (funext fun s ↦ hfg _ v.2 s)

/-- The end point of paths of members is a Kan fibration: it is the start of the reversed paths,
which end at the base member. -/
theorem fibration_endHom (e : M) : Fibration (F.endHom e) := by
  let rev : (F.paths e).space ⟶ (F.pathsTo (F.sub fun m ↦ m = e)).space :=
    (F.paths e).pushHom _ (fun γ ↦ γ ∘ σ) fun {P} _ v hv ↦
      ⟨F.comp hv.1 ((ContinuousMap.id _).prodMap ⟨σ, unitInterval.continuous_symm⟩),
        F.comp hv.1 ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (σ 1))),
        fun x ↦ (congrArg (v x) unitInterval.symm_one).trans (hv.2 x)⟩
  have : IsIso rev := isIso_pushHom _ (fun γ ↦ γ ∘ σ) _
    (fun {P} _ v hv ↦ ⟨F.comp hv.1 ((ContinuousMap.id _).prodMap ⟨σ, unitInterval.continuous_symm⟩),
      fun x ↦ (congrArg (v x) unitInterval.symm_zero).trans (hv.2.2 x)⟩)
    (fun v _ x ↦ funext fun t ↦ congrArg (v x) (unitInterval.symm_symm t))
    (fun v _ x ↦ funext fun t ↦ congrArg (v x) (unitInterval.symm_symm t))
  have h := F.fibration_startHom (F' := F.sub fun m ↦ m = e) fun _ hv ↦ hv.1
  rw [show F.endHom e = rev ≫ F.startHom _ by
    ext L v
    exact Subtype.ext (funext fun s ↦ congrArg (v.1 s) unitInterval.symm_zero.symm)]
  infer_instance

/-- An operation gives a weak equivalence of spaces of paths: both are contractible. -/
theorem isWeakEquivalence_pathsHom {e : M} {e' : N} (f : M → N) (he : f e = e')
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v))
    (hbase : F.IsMember fun _ : Unit ↦ e) :
    Canon.IsWeakEquivalence (pathsHom f he hf) := by
  let g : (G.paths e').space ⟶ (F.paths e).space :=
    (G.paths e').pushHom (F.paths e) (fun _ _ ↦ e) fun _ _ ↦
      ⟨isMember_const hbase _, fun _ ↦ rfl⟩
  refine Canon.IsWeakEquivalence.of_homotopy_inverse _ g ?_ ?_
  · exact pushHomotopy (F := F.paths e) (G := F.paths e) (f := fun _ _ ↦ e) (g := id)
      (fun _ _ ↦ ⟨isMember_const hbase _, fun _ ↦ rfl⟩) (fun _ hv ↦ hv)
      (fun γ a t ↦ γ (a * t))
      (fun {P} _ v hv ↦ ⟨F.comp hv.1 ⟨fun p : (P × I) × I ↦ (p.1.1, p.1.2 * p.2), by fun_prop⟩,
        fun p ↦ (congrArg (v p.1) (mul_zero p.2)).trans (hv.2 p.1)⟩)
      (fun v hv x ↦ funext fun t ↦ (congrArg (v x) (zero_mul t)).trans (hv.2 x))
      (fun v _ x ↦ funext fun t ↦ congrArg (v x) (one_mul t))
  · exact pushHomotopy (F := G.paths e') (G := G.paths e') (f := fun _ ↦ f ∘ fun _ ↦ e) (g := id)
      (fun _ _ ↦ ⟨hf _ (isMember_const hbase _), fun _ ↦ he⟩) (fun _ hv ↦ hv)
      (fun γ a t ↦ γ (a * t))
      (fun {P} _ v hv ↦ ⟨G.comp hv.1 ⟨fun p : (P × I) × I ↦ (p.1.1, p.1.2 * p.2), by fun_prop⟩,
        fun p ↦ (congrArg (v p.1) (mul_zero p.2)).trans (hv.2 p.1)⟩)
      (fun v hv x ↦ funext fun t ↦ ((congrArg (v x) (zero_mul t)).trans (hv.2 x)).trans he.symm)
      (fun v _ x ↦ funext fun t ↦ congrArg (v x) (one_mul t))

end CobordismProgram.Submanifolds.FamilyClass
