import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiagramTensor
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.CellPolynomials
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The stages of the algebra of a diagram

The simplicial algebra of a diagram of polynomial algebras is exhausted by those of its
restrictions to the skeleta of the shape. Each stage is, in every dimension, the polynomial algebra
over the one before on the pairs of a nondegenerate simplex with a variable of its algebra and an
operator onto that simplex, and the family of points of the semifree algebra of the diagram maps
it to the stages of the tower.

* `DerivedGeometry.skeletonAlgebra p N`, with `skeletonIncl`, `skeletonStep`, `skeletonVariable`.
* `DerivedGeometry.bijective_skeletonEval`: the stages are polynomial algebras over each other.
* `DerivedGeometry.skeletonForms p N`: the maps to the cycles of the stages of the tower.
-/

universe u

open CategoryTheory Opposite Simplicial MvPolynomial

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))

/-- Evaluation of polynomials in some of the variables over polynomials in the others is
bijective. -/
theorem bijective_eval₂Hom_of_bijective_sumElim {Q V W : Type u} (x : Q → W) (f : V → W)
    (h : Function.Bijective (Sum.elim x f)) (φ : MvPolynomial V k →+* MvPolynomial W k)
    (hφ : φ = (rename f).toRingHom) :
    Function.Bijective (eval₂Hom φ fun r => (X (x r) : MvPolynomial W k)) := by
  let g : MvPolynomial Q (MvPolynomial V k) ≃+* MvPolynomial W k :=
    (sumRingEquiv k Q V).symm.trans (renameEquiv k (Equiv.ofBijective _ h)).toRingEquiv
  have hC : ∀ a, g (C a) = rename f a := fun a => by
    induction a using MvPolynomial.induction_on with
    | add a b ha hb => rw [C.map_add, map_add, ha, hb, map_add]
    | mul_X a v ha =>
      rw [C.map_mul, map_mul, ha, map_mul]
      simp [g]
    | C r => simp [g]
  have hg : eval₂Hom φ (fun r => (X (x r) : MvPolynomial W k)) = g.toRingHom := by
    refine ringHom_ext (fun a => ?_) fun r => ?_
    · rw [eval₂Hom_C, hφ]
      exact (hC a).symm
    · rw [eval₂Hom_X']
      simp [g]
  exact hg ▸ g.bijective

/-- An identification of polynomial algebras renames the variables. -/
theorem eqToHom_X {a b : PolynomialAlgebraCat k} (h : a = b) (i : Fin a.arity) :
    (show a.Ring →ₐ[k] b.Ring from eqToHom h) (X i) =
      X (Fin.cast (congrArg PolynomialAlgebraCat.arity h) i) := by
  subst h
  rfl

/-- The simplicial algebra of the restriction of a diagram to the skeleton of simplices of
dimension less than `N`. -/
abbrev skeletonAlgebra (N : ℕ) : SimplicialObject (CommAlgCat.{u} k) :=
  diagramAlgebra ((K.skeleton N).ι ≫ p)

/-- The inclusion of a stage. -/
def skeletonIncl (N : ℕ) : skeletonAlgebra p N ⟶ diagramAlgebra p :=
  diagramAlgebra.desc _ (PointsFamily.restrict (K.skeleton N).ι (diagramAlgebra.points p))

/-- The inclusion of a stage in the next one. -/
def skeletonStep (N : ℕ) : skeletonAlgebra p N ⟶ skeletonAlgebra p (N + 1) :=
  diagramAlgebra.desc _ (PointsFamilyOn.mono (K.skeleton.monotone (Nat.le_succ N))
    (diagramAlgebra.points ((K.skeleton (N + 1)).ι ≫ p)))

/-- The variables of a stage in one dimension. -/
abbrev SkeletonVariables (N : ℕ) (d : SimplexCategoryᵒᵖ) : Type u :=
  Σ s : ((K.skeleton N : K.Subcomplex) : SSet).obj d,
    Fin (diagramSource ((K.skeleton N).ι ≫ p) s).arity

variable {p}

/-- A variable of a stage as a variable of the whole. -/
def SkeletonVariables.incl {N : ℕ} {d : SimplexCategoryᵒᵖ} (x : SkeletonVariables p N d) :
    Σ s : K.obj d, Fin (diagramSource p s).arity :=
  ⟨x.1.1, x.2⟩

/-- A variable of a stage as a variable of the next. -/
def SkeletonVariables.step {N : ℕ} {d : SimplexCategoryᵒᵖ} (x : SkeletonVariables p N d) :
    SkeletonVariables p (N + 1) d :=
  ⟨⟨x.1.1, K.skeleton.monotone (Nat.le_succ N) _ x.1.2⟩, x.2⟩

theorem SkeletonVariables.incl_injective {N : ℕ} {d : SimplexCategoryᵒᵖ} :
    Function.Injective (SkeletonVariables.incl : SkeletonVariables p N d → _) := by
  rintro ⟨⟨s, hs⟩, i⟩ ⟨⟨s', hs'⟩, i'⟩ h
  obtain rfl : s = s' := congrArg Sigma.fst h
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rfl

theorem skeletonIncl_app (N : ℕ) (d : SimplexCategoryᵒᵖ) :
    ((skeletonIncl p N).app d).hom =
      rename (SkeletonVariables.incl : SkeletonVariables p N d → _) := by
  show jointDesc (fun s : ((K.skeleton N : K.Subcomplex) : SSet).obj d =>
    jointIncl (diagramSource p (n := d)) s.1) = _
  exact algHom_ext fun x => (aeval_X _ x).trans
    ((jointIncl_X (R := diagramSource p (n := d)) x.1.1 x.2).trans
      (rename_X (SkeletonVariables.incl (p := p)) x).symm)

theorem skeletonStep_app (N : ℕ) (d : SimplexCategoryᵒᵖ) :
    ((skeletonStep p N).app d).hom =
      rename (SkeletonVariables.step : SkeletonVariables p N d → _) := by
  show jointDesc (fun s : ((K.skeleton N : K.Subcomplex) : SSet).obj d =>
    jointIncl (diagramSource ((K.skeleton (N + 1)).ι ≫ p) (n := d))
      (⟨s.1, K.skeleton.monotone (Nat.le_succ N) _ s.2⟩ :
        ((K.skeleton (N + 1) : K.Subcomplex) : SSet).obj d)) = _
  exact algHom_ext fun x => (aeval_X _ x).trans
    ((jointIncl_X (R := diagramSource ((K.skeleton (N + 1)).ι ≫ p) (n := d))
      (⟨x.1.1, K.skeleton.monotone (Nat.le_succ N) _ x.1.2⟩ :
        ((K.skeleton (N + 1) : K.Subcomplex) : SSet).obj d) x.2).trans
      (rename_X (SkeletonVariables.step (p := p)) x).symm)

variable (p) in
theorem skeletonStep_incl (N : ℕ) :
    skeletonStep p N ≫ skeletonIncl p (N + 1) = skeletonIncl p N := by
  refine NatTrans.ext (funext fun d => CommAlgCat.hom_ext ?_)
  show ((skeletonIncl p (N + 1)).app d).hom.comp ((skeletonStep p N).app d).hom = _
  rw [skeletonIncl_app, skeletonIncl_app, skeletonStep_app]
  exact rename_comp_rename (R := k) _ _

variable (p) in
theorem skeletonIncl_injective (N : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((skeletonIncl p N).app d).hom := by
  rw [skeletonIncl_app]
  exact rename_injective _ SkeletonVariables.incl_injective

variable (p) in
theorem skeletonStep_injective (N : ℕ) (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((skeletonStep p N).app d).hom := by
  rw [skeletonStep_app]
  refine rename_injective _ fun x y h => SkeletonVariables.incl_injective ?_
  exact congrArg (SkeletonVariables.incl (p := p) (N := N + 1)) h

variable (p) in
/-- Every element is in the stages from the one above its dimension on. -/
theorem skeletonIncl_surjective {N : ℕ} {d : SimplexCategoryᵒᵖ} (hd : d.unop.len < N) :
    Function.Surjective ((skeletonIncl p N).app d).hom := by
  rw [skeletonIncl_app]
  exact rename_surjective _ fun x =>
    ⟨⟨⟨x.1, SSet.mem_skeleton (i := d.unop.len) _ x.1 hd⟩, x.2⟩, rfl⟩

variable (p) in
/-- The stage of the empty skeleton is the ground ring. -/
theorem bijective_algebraMap_skeletonAlgebra_zero (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (algebraMap k ((skeletonAlgebra p 0).obj d)) := by
  have key : ∀ {A : K.Subcomplex}, A = ⊥ → ∀ (x : K.obj d), x ∈ A.obj d → False :=
    fun hA x hx => by
      subst hA
      exact hx
  have : IsEmpty (SkeletonVariables p 0 d) :=
    ⟨fun x => key (SSet.skeleton_zero K) x.1.1 x.1.2⟩
  exact ⟨C_injective _ _, C_surjective _⟩

section Variable

variable {N : ℕ}

/-- The new simplex of a pair of a nondegenerate simplex and an operator onto it. -/
theorem cellSimplex_notMem (τ : K.nonDegenerate N) {d : SimplexCategoryᵒᵖ} (θ : CellIndex N d) :
    K.map θ.1.op τ.1 ∉ (K.skeleton N).obj d := by
  induction d using Opposite.rec with
  | op d =>
  induction d using SimplexCategory.rec with
  | _ d =>
  exact fun h => PointsFamilyOn.not_surjective_of_map_mem τ θ.1 h
    fun i => θ.2 (Set.mem_univ i)

/-- The variable of a nondegenerate simplex and a variable of its algebra. -/
def skeletonVariable (q : Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity) :
    (skeletonAlgebra p (N + 1)).obj (op ⦋N⦌) :=
  X (⟨⟨q.1.1, SSet.mem_skeleton _ _ (Nat.lt_succ_self N)⟩, q.2⟩ :
    SkeletonVariables p (N + 1) (op ⦋N⦌))

/-- Off the operators onto the simplex the pullbacks of a new variable come from the stage
before. -/
theorem exists_skeletonStep_eq_map
    (q : Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity) {d : SimplexCategoryᵒᵖ}
    (θ : d.unop ⟶ ⦋N⦌) (hθ : ¬CoversVertices Set.univ θ) :
    ∃ a, ((skeletonStep p N).app d).hom a =
      ((skeletonAlgebra p (N + 1)).map θ.op).hom (skeletonVariable q) := by
  have hmem : K.map θ.op q.1.1 ∈ (K.skeleton N).obj d := by
    cases N with
    | zero => exact absurd (fun y _ => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩) hθ
    | succ M =>
      induction d using Opposite.rec with
      | op d =>
      induction d using SimplexCategory.rec with
      | _ d =>
      obtain ⟨j, φ', rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ
        fun hs => hθ fun y _ => hs y
      rw [op_comp, Functor.map_comp_apply]
      exact (K.skeleton _).map φ'.op (SSet.mem_skeleton _ _ (Nat.lt_succ_self M))
  refine ⟨jointIncl (diagramSource ((K.skeleton N).ι ≫ p) (n := d)) ⟨_, hmem⟩
    ((show (diagramSource p q.1.1).Ring →ₐ[k] (diagramSource p (K.map θ.op q.1.1)).Ring from
      diagramTransition p θ.op q.1.1) (X q.2)), ?_⟩
  let s₀ : ((K.skeleton (N + 1) : K.Subcomplex) : SSet).obj (op ⦋N⦌) :=
    ⟨q.1.1, SSet.mem_skeleton _ _ (Nat.lt_succ_self N)⟩
  refine Eq.trans ?_ (congrArg ((skeletonAlgebra p (N + 1)).map θ.op).hom
    (jointIncl_X (R := diagramSource ((K.skeleton (N + 1)).ι ≫ p) (n := op ⦋N⦌)) s₀ q.2))
  refine Eq.trans ?_ (DFunLike.congr_fun
    ((diagramAlgebra.points ((K.skeleton (N + 1)).ι ≫ p)).map_point θ.op s₀) (X q.2)).symm
  exact DFunLike.congr_fun (jointDesc_comp_jointIncl
    (fun t : ((K.skeleton N : K.Subcomplex) : SSet).obj d =>
      jointIncl (diagramSource ((K.skeleton (N + 1)).ι ≫ p) (n := d))
        (⟨t.1, K.skeleton.monotone (Nat.le_succ N) _ t.2⟩ :
          ((K.skeleton (N + 1) : K.Subcomplex) : SSet).obj d))
    (⟨_, hmem⟩ : ((K.skeleton N : K.Subcomplex) : SSet).obj d))
    ((show (diagramSource p q.1.1).Ring →ₐ[k] (diagramSource p (K.map θ.op q.1.1)).Ring from
      diagramTransition p θ.op q.1.1) (X q.2))

/-- The variable of an operator onto the simplex and a new variable. -/
def newVariable (q : Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity)
    {d : SimplexCategoryᵒᵖ} (θ : CellIndex N d) : SkeletonVariables p (N + 1) d :=
  ⟨⟨K.map θ.1.op q.1.1,
      (K.skeleton (N + 1)).map θ.1.op (SSet.mem_skeleton _ _ (Nat.lt_succ_self N))⟩,
    Fin.cast (congrArg PolynomialAlgebraCat.arity (diagramSource_map_of_zero p θ.1.op q.1.1
      (PointsFamilyOn.toOrderHom_zero_of_surjective fun i => θ.2 (Set.mem_univ i))).symm) q.2⟩

/-- An operator onto the simplex takes a new variable to a new variable. -/
theorem map_skeletonVariable (q : Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity)
    {d : SimplexCategoryᵒᵖ} (θ : CellIndex N d) :
    ((skeletonAlgebra p (N + 1)).map θ.1.op).hom (skeletonVariable q) = X (newVariable q θ) := by
  refine (aeval_X _ _).trans ?_
  refine Eq.trans (congrArg (jointIncl _ _) ?_) (jointIncl_X _ _)
  exact (congrArg (fun f : diagramSource p q.1.1 ⟶ diagramSource p (K.map θ.1.op q.1.1) =>
      (show (diagramSource p q.1.1).Ring →ₐ[k] (diagramSource p (K.map θ.1.op q.1.1)).Ring from f)
        (X q.2))
    (diagramTransition_of_zero p θ.1.op q.1.1
      (PointsFamilyOn.toOrderHom_zero_of_surjective fun i => θ.2 (Set.mem_univ i)))).trans
        (eqToHom_X _ _)

/-- The variables of a stage are those of the one before and the new ones. -/
theorem bijective_newVariable_step (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (Sum.elim
      (fun r : (Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity) × CellIndex N d =>
        newVariable r.1 r.2) SkeletonVariables.step) := by
  constructor
  · rintro (⟨⟨τ, i⟩, θ⟩ | ⟨⟨s, hs⟩, i⟩) (⟨⟨τ', i'⟩, θ'⟩ | ⟨⟨s', hs'⟩, i'⟩) h
    · have hσ : K.map θ.1.op τ.1 = K.map θ'.1.op τ'.1 :=
        congrArg (fun x : SkeletonVariables p (N + 1) d => x.1.1) h
      induction d using Opposite.rec with
      | op d =>
      induction d using SimplexCategory.rec with
      | _ d =>
      have : Epi θ.1 := SimplexCategory.epi_iff_surjective.2 fun i => θ.2 (Set.mem_univ i)
      obtain rfl : θ = θ' := Subtype.ext (K.unique_nonDegenerate_map _ θ.1 τ rfl θ'.1 τ' hσ)
      obtain rfl : τ = τ' := K.unique_nonDegenerate_simplex _ θ.1 τ rfl θ.1 τ' hσ
      obtain rfl := Fin.cast_injective _ (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
      rfl
    · have hσ : K.map θ.1.op τ.1 = s' :=
        congrArg (fun x : SkeletonVariables p (N + 1) d => x.1.1) h
      exact absurd (Set.mem_of_eq_of_mem hσ hs') (cellSimplex_notMem τ θ)
    · have hσ : s = K.map θ'.1.op τ'.1 :=
        congrArg (fun x : SkeletonVariables p (N + 1) d => x.1.1) h
      exact absurd (Set.mem_of_eq_of_mem hσ.symm hs) (cellSimplex_notMem τ' θ')
    · obtain rfl : s = s' := congrArg (fun x : SkeletonVariables p (N + 1) d => x.1.1) h
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      rfl
  · rintro ⟨⟨σ, hσ⟩, i⟩
    by_cases h : σ ∈ (K.skeleton N).obj d
    · exact ⟨Sum.inr ⟨⟨σ, h⟩, i⟩, rfl⟩
    · obtain ⟨θ, τ, hs, rfl⟩ := PointsFamilyOn.exists_epi_of_mem_skeleton_succ hσ h
      exact ⟨Sum.inl ⟨⟨τ, Fin.cast (congrArg PolynomialAlgebraCat.arity
        (diagramSource_map_of_zero p θ τ.1 (PointsFamilyOn.toOrderHom_zero_of_surjective hs))) i⟩,
        ⟨θ.unop, fun i _ => hs i⟩⟩, rfl⟩

variable (p N) in
/-- The polynomials over a stage in the new variables, evaluated in the next stage. -/
def skeletonEval (d : SimplexCategoryᵒᵖ) :
    MvPolynomial ((Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity) × CellIndex N d)
      ((skeletonAlgebra p N).obj d) →+* (skeletonAlgebra p (N + 1)).obj d :=
  eval₂Hom ((skeletonStep p N).app d).hom.toRingHom fun r =>
    ((skeletonAlgebra p (N + 1)).map r.2.1.op).hom (skeletonVariable r.1)

variable (p N) in
/-- A stage is the polynomial algebra over the one before in the new variables. -/
theorem bijective_skeletonEval (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (skeletonEval p N d) :=
  Eq.mpr
    (congrArg₂ (fun (f : (skeletonAlgebra p N).obj d →+* (skeletonAlgebra p (N + 1)).obj d)
        (x : (Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity) × CellIndex N d →
          (skeletonAlgebra p (N + 1)).obj d) => Function.Bijective (eval₂Hom f x))
      (congrArg AlgHom.toRingHom (skeletonStep_app N d))
      (funext fun r => map_skeletonVariable r.1 r.2))
    (bijective_eval₂Hom_of_bijective_sumElim _ _ (bijective_newVariable_step d) _ rfl)

end Variable

section Forms

variable [Algebra ℚ k] (p)

/-- The map from a stage to the cycles of the stage of the tower. -/
def skeletonForms (N : ℕ) :
    skeletonAlgebra p N ⟶ cycleAlgebra ((diagramTower p).stage N).R :=
  diagramAlgebra.desc _ ((diagramTower p).stage N).state

/-- The maps of the stages are restrictions of the map of the whole. -/
theorem skeletonForms_emb (N : ℕ) :
    skeletonForms p N ≫ cycleAlgebraMap (CellTower.embHom (diagramTower p) N) =
      skeletonIncl p N ≫ diagramAlgebra.desc p (cellPoints p) := by
  refine diagramAlgebra.hom_ext _ (PointsFamily.ext (funext fun d => funext fun s => ?_))
  exact ((congrArg ((cycleAlgebraMap (CellTower.embHom (diagramTower p) N)).app d).hom.comp
      (jointDesc_comp_jointIncl (fun t => ((diagramTower p).stage N).state.point t) s)).trans
        (cellPoints_value s.1 s.2).symm).trans
    ((congrArg ((diagramAlgebra.desc p (cellPoints p)).app d).hom.comp
      (jointDesc_comp_jointIncl
        (fun t : ((K.skeleton N : K.Subcomplex) : SSet).obj d =>
          jointIncl (diagramSource p (n := d)) t.1) s)).trans
      (jointDesc_comp_jointIncl (fun t : K.obj d => (cellPoints p).point t) s.1)).symm

/-- The maps of the stages are compatible. -/
theorem skeletonForms_step (N : ℕ) :
    skeletonStep p N ≫ skeletonForms p (N + 1) =
      skeletonForms p N ≫ cycleAlgebraMap ((diagramTower p).cells N).incl := by
  refine diagramAlgebra.hom_ext _ (PointsFamily.ext (funext fun d => funext fun s => ?_))
  let s' (t : ((K.skeleton N : K.Subcomplex) : SSet).obj d) :
      ((K.skeleton (N + 1) : K.Subcomplex) : SSet).obj d :=
    ⟨t.1, K.skeleton.monotone (Nat.le_succ N) _ t.2⟩
  refine ((congrArg ((skeletonForms p (N + 1)).app d).hom.comp
      (jointDesc_comp_jointIncl
        (fun t => jointIncl (diagramSource ((K.skeleton (N + 1)).ι ≫ p) (n := d)) (s' t)) s)).trans
      (jointDesc_comp_jointIncl
        (fun t => ((diagramTower p).stage (N + 1)).state.point t) (s' s))).trans ?_
  exact (congrArg (fun c : PointsFamilyOn p (K.skeleton N) _ => c.point s)
    (exists_nextFamily ((diagramTower p).stage N).state).choose_spec.1).trans
      (congrArg ((cycleAlgebraMap ((diagramTower p).cells N).incl).app d).hom.comp
        (jointDesc_comp_jointIncl (fun t => ((diagramTower p).stage N).state.point t) s)).symm

/-- A new variable goes to the point of its cell. -/
theorem skeletonForms_skeletonVariable {N : ℕ}
    (q : Σ τ : K.nonDegenerate N, Fin (diagramSource p τ.1).arity) :
    ((skeletonForms p (N + 1)).app (op ⦋N⦌)).hom (skeletonVariable q) =
      cellPoint ((diagramTower p).stage N).state q := by
  refine (aeval_X _ _).trans ?_
  exact (DFunLike.congr_fun
    ((exists_nextFamily ((diagramTower p).stage N).state).choose_spec.2 q.1) (X q.2)).trans
      (aeval_X _ _)

end Forms

end DerivedGeometry
