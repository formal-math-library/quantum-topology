import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.LoopSpaces
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Omega
import Canon.Lemmas.CobordismProgram.Realization.ProdInterval

/-!
# The stabilisation of a singular complex

Singular simplices of a loop space are the simplicial loops of singular simplices, by the
homeomorphism `|Δ[k] × Δ[1]| ≅ |Δ[k]| × [0, 1]`.  Iterated, with the last coordinate evaluated
first, this identifies the stabilisation of a spectrum with the simplicial stabilisation of its
singular complex, compatibly with the two units.

## Main definitions

* `CobordismProgram.stabilisationBridge`: the natural comparison of the two stabilisations.

## Main results

* `CobordismProgram.isIso_stabilisationBridge_app`: it is an isomorphism at every level.
* `CobordismProgram.isIso_adjointStructureMap_stabilisation`: the stabilisation is Ω.
* `CobordismProgram.stabilisationUnit_bridge`: it carries one unit into the other.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open scoped unitInterval

noncomputable section

namespace CobordismProgram

open SSet (loopLift loopEval loopLevel_hom_ext)

namespace stabilisationBridge

open stabilisation SimplicialStabilisation

/-- Evaluating a composite evaluates the second map. -/
theorem comp_eval {L : SSet.{0}} {ℓ : 𝟙_ SSet.{0} ⟶ L} {Y Y' : SSet.{0}} (a : Y' ⟶ Y)
    (b : Y ⟶ SSet.SymmetricSpectrum.loopLevel L ℓ) :
    ((a ≫ b) ▷ Δ[1]) ≫ loopEval = (a ▷ Δ[1]) ≫ (b ▷ Δ[1]) ≫ loopEval := by
  rw [comp_whiskerRight, Category.assoc]

section Descent

variable {W : TopCat.{0}} {m : ℕ}

/-- The base vertex of a singular complex. -/
abbrev pointVertex (w₀ : W) : 𝟙_ SSet.{0} ⟶ TopCat.toSSet.obj W :=
  SSet.const (TopCat.toSSetObj₀Equiv.symm w₀)

/-- The coordinates of a simplex of the cylinder. -/
theorem simplexHomeo_toTopSimplexMap {k : SimplexCategory} (φ : k ⟶ ⦋m⦌)
    (e : (Δ[1] : SSet.{0}).obj (op k)) (w : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    Realization.simplexHomeo m (SSet.toTopSimplexMap
        ((SSet.stdSimplex.objEquiv.symm φ, e) : ((Δ[m] ⊗ Δ[1] : SSet.{0})).obj (op k)) w) =
      (_root_.stdSimplex.map φ w, intervalWeight e w) := by
  refine Prod.ext ?_ (Realization.height_toTopSimplexMap _ w)
  have hb := Realization.base_toTopSimplexMap
    ((SSet.stdSimplex.objEquiv.symm φ, e) : ((Δ[m] ⊗ Δ[1] : SSet.{0})).obj (op k)) w
  exact (congrArg (fun a => (⦋m⦌ : SimplexCategory).toTopHomeo a) hb).trans
    (Realization.toTopHomeo_toTopSimplexMap φ w)

/-- The adjunct of a map to a singular complex at a point of a simplex. -/
theorem homEquiv_symm_toTopSimplexMap {K : SSet.{0}} (f : K ⟶ TopCat.toSSet.obj W)
    {k : SimplexCategory} (p : K.obj (op k)) (w : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    ((sSetTopAdj.homEquiv K W).symm f).hom (SSet.toTopSimplexMap p w) =
      TopCat.toSSetObjEquiv W (op k) (f.app (op k) p) w := by
  have h := (sSetTopAdj.homEquiv K W).apply_symm_apply f
  rw [Adjunction.homEquiv_unit] at h
  exact DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv W (op k))
    (ConcreteCategory.congr_hom (congr_app h (op k)) p)) w

/-- A simplex of loops of singular simplices is a continuous map of the prism. -/
theorem exists_map_prism (w₀ : W)
    (g : (SSet.SymmetricSpectrum.loopLevel (TopCat.toSSet.obj W) (pointVertex w₀)).obj (op ⦋m⦌)) :
    ∃ G : C(_root_.stdSimplex ℝ (Fin (m + 1)) × I, W),
      (∀ z t, t = (0 : I) ∨ t = 1 → G (z, t) = w₀) ∧
        ∀ (k : SimplexCategory) (p : ((Δ[m] ⊗ Δ[1] : SSet.{0})).obj (op k))
          (w : _root_.stdSimplex ℝ (Fin (k.len + 1))),
          G (Realization.simplexHomeo m (SSet.toTopSimplexMap p w)) =
            TopCat.toSSetObjEquiv W (op k) (g.1.app (op k) p) w := by
  let g₁ : (Δ[m] ⊗ Δ[1] : SSet.{0}) ⟶ TopCat.toSSet.obj W := g.1
  let F : C(|(Δ[m] ⊗ Δ[1] : SSet.{0})|, W) := ((sSetTopAdj.homEquiv _ W).symm g₁).hom
  let G : C(_root_.stdSimplex ℝ (Fin (m + 1)) × I, W) :=
    F.comp ((Realization.simplexHomeo m).symm : C(_, _))
  have hG : ∀ (k : SimplexCategory) (p : ((Δ[m] ⊗ Δ[1] : SSet.{0})).obj (op k))
      (w : _root_.stdSimplex ℝ (Fin (k.len + 1))),
      G (Realization.simplexHomeo m (SSet.toTopSimplexMap p w)) =
        TopCat.toSSetObjEquiv W (op k) (g₁.app (op k) p) w := fun k p w =>
    (congrArg F ((Realization.simplexHomeo m).symm_apply_apply _)).trans
      (homEquiv_symm_toTopSimplexMap g₁ p w)
  refine ⟨G, fun z t ht => ?_, hG⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 2,
      stdSimplexHomeomorphUnitInterval (_root_.stdSimplex.vertex (S := ℝ) i) = t := by
    rcases ht with rfl | rfl
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  let e : (Δ[1] : SSet.{0}).obj (op ⦋m⦌) :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋1⦌ i)
  have he : e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋m⦌) := fun hsurj => by
    obtain ⟨a₀, ha₀⟩ := hsurj 0
    obtain ⟨a₁, ha₁⟩ := hsurj 1
    exact absurd (ha₀.symm.trans ha₁) (by decide)
  have hv : _root_.stdSimplex.map (fun _ : Fin (m + 1) => i) z =
      _root_.stdSimplex.vertex (S := ℝ) i := by
    refine _root_.stdSimplex.ext (funext fun l => ?_)
    rw [Realization.map_apply_eq_sum]
    by_cases hl : l = i
    · subst hl; simp [_root_.stdSimplex.sum_eq_one]
    · simp [hl, Ne.symm hl]
  have hp : Realization.simplexHomeo m (SSet.toTopSimplexMap
      ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌), e) : ((Δ[m] ⊗ Δ[1] : SSet.{0})).obj (op ⦋m⦌)) z) =
        (z, t) :=
    (simplexHomeo_toTopSimplexMap _ e z).trans (Prod.ext (_root_.stdSimplex.map_id_apply z)
      ((congrArg stdSimplexHomeomorphUnitInterval hv).trans hi))
  rw [← hp]
  refine (hG ⦋m⦌ _ z).trans ?_
  have hb := congrArg (fun F => F.app (op ⦋m⦌)
    ((SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)), ⟨e, he⟩)) g.2
  exact DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquiv W (op ⦋m⦌)) hb) z

end Descent

variable (E : SequentialSpectrum.{0})

/-- The base vertex of a stage of loops. -/
def baseVertex (n q : ℕ) : 𝟙_ SSet.{0} ⟶ TopCat.toSSet.obj (loopStage (spectrumShift E n) q) :=
  pointVertex (W := loopStage (spectrumShift E n) q) GenLoop.const

/-- The evaluation is based at the ends. -/
theorem evalSimplices_boundary (n q : ℕ) :
    ((TopCat.toSSet.obj (loopStage (spectrumShift E n) (q + 1))) ◁ (∂Δ[1]).ι) ≫
      evalSimplices E n q = toUnit _ ≫ baseVertex E (n + 1) q := by
  ext k ⟨x, e, he⟩
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  exact evalLast_end E n q (intervalWeight_boundary e he z) _

/-- Singular simplices of loops, as loops of singular simplices. -/
def loopSimplices (n q : ℕ) : TopCat.toSSet.obj (loopStage (spectrumShift E n) (q + 1)) ⟶
    SSet.SymmetricSpectrum.loopLevel (TopCat.toSSet.obj (loopStage (spectrumShift E (n + 1 : ℕ)) q))
      (baseVertex E (n + 1) q) :=
  loopLift (evalSimplices E n q) (evalSimplices_boundary E n q)

/-- Evaluating the loops of a simplex evaluates the simplex. -/
theorem loopSimplices_eval (n q : ℕ) :
    (loopSimplices E n q ▷ Δ[1]) ≫ loopEval = evalSimplices E n q :=
  SSet.whiskerRight_loopLift_loopEval _ _

variable {E}

/-- The value of the loop of singular simplices of a simplex at a simplex of the cylinder. -/
theorem loopSimplices_apply (n q m : ℕ)
    (x : (TopCat.toSSet.obj (loopStage (spectrumShift E n) (q + 1))).obj (op ⦋m⦌))
    (k : SimplexCategory) (p : ((Δ[m] ⊗ Δ[1] : SSet.{0})).obj (op k))
    (w : _root_.stdSimplex ℝ (Fin (k.len + 1))) :
    TopCat.toSSetObjEquiv _ (op k) ((((loopSimplices E n q).app (op ⦋m⦌) x).1).app (op k) p) w =
      evalLast E n q ((Realization.simplexHomeo m (SSet.toTopSimplexMap p w)).2,
        TopCat.toSSetObjEquiv _ (op ⦋m⦌) x
          (Realization.simplexHomeo m (SSet.toTopSimplexMap p w)).1) := by
  obtain ⟨s, e⟩ := p
  obtain ⟨φ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective s
  refine Eq.trans ?_ (congrArg (fun r : _root_.stdSimplex ℝ (Fin (m + 1)) × I =>
    evalLast E n q (r.2, TopCat.toSSetObjEquiv _ (op ⦋m⦌) x r.1))
    (simplexHomeo_toTopSimplexMap φ e w)).symm
  refine (congrArg
    (fun y => TopCat.toSSetObjEquiv _ (op k) ((evalSimplices E n q).app (op k) (y, e)) w)
    (SSet.yonedaEquiv_symm_app_objEquiv_symm x φ)).trans ?_
  rfl

/-- A based family of loops one level up is the evaluation of a family of loops. -/
theorem exists_evalLast_eq (n q : ℕ) {Z : Type} [TopologicalSpace Z]
    (G : C(Z × I, loopStage (spectrumShift E (n + 1 : ℕ)) q))
    (hG : ∀ z t, t = (0 : I) ∨ t = 1 → G (z, t) = GenLoop.const) :
    ∃ x : C(Z, loopStage (spectrumShift E n) (q + 1)),
      ∀ z t, evalLast E n q (t, x z) = G (z, t) := by
  let h₀ : n + 1 + q = n + (q + 1) := Nat.succ_add n q
  let val : Z → (Fin (q + 1) → I) → E.space (n + (q + 1)) := fun z v =>
    castSpace E h₀ (DFunLike.coe (G (z, v (Fin.last q))) (Fin.init v))
  have hval : Continuous fun p : Z × (Fin (q + 1) → I) => val p.1 p.2 := by
    refine (castSpace E h₀).continuous.comp ?_
    exact continuous_eval.comp
      (f := fun p : Z × (Fin (q + 1) → I) =>
        ((G (p.1, p.2 (Fin.last q))).1, Fin.init p.2))
      ((continuous_subtype_val.comp (G.continuous.comp (continuous_fst.prodMk
        ((continuous_apply (Fin.last q)).comp continuous_snd)))).prodMk
        (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_snd))
  have hb : ∀ z, ∀ v ∈ Cube.boundary (Fin (q + 1)), val z v = E.base (n + (q + 1)) := by
    rintro z v ⟨i, hi⟩
    refine Eq.trans (congrArg (castSpace E h₀) ?_) (castSpace_base E h₀)
    induction i using Fin.lastCases with
    | last => exact DFunLike.congr_fun (hG z _ hi) _
    | cast j => exact (G (z, _)).2 _ ⟨j, hi⟩
  refine ⟨⟨fun z => ⟨⟨val z, hval.comp (Continuous.prodMk_right z)⟩, hb z⟩,
    Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ hval) _⟩,
    fun z t => GenLoop.ext _ _ fun v => ?_⟩
  rw [evalLast_apply]
  have hc : ∀ {a b : ℕ} (h : a = b) (y : E.space a),
      castSpace E h.symm (castSpace E h y) = y := by
    rintro a _ rfl y
    rfl
  refine (hc h₀ _).trans ?_
  simp only [Fin.snoc_last, Fin.init_snoc]
  rfl

/-- A family of loops is determined by the evaluations. -/
theorem eq_of_evalLast_eq (n q : ℕ) (γ γ' : loopStage (spectrumShift E n) (q + 1))
    (h : ∀ t, evalLast E n q (t, γ) = evalLast E n q (t, γ')) : γ = γ' := by
  refine GenLoop.ext _ _ fun v => ?_
  have e := congrArg (castSpace E (Nat.succ_add n q))
    (congrArg (fun δ : loopStage (spectrumShift E (n + 1 : ℕ)) q => DFunLike.coe δ (Fin.init v))
      (h (v (Fin.last q))))
  have hc : ∀ {a b : ℕ} (h : a = b) (y : E.space b),
      castSpace E h (castSpace E h.symm y) = y := by
    rintro a _ rfl y
    rfl
  refine (congrArg γ.1 (Fin.snoc_init_self v).symm).trans ?_
  refine Eq.trans ?_ (congrArg γ'.1 (Fin.snoc_init_self v))
  exact (hc _ _).symm.trans (e.trans (hc _ _))

/-- Loops of singular simplices are determined by the families. -/
theorem loopSimplices_injective (n q m : ℕ) :
    Function.Injective ((loopSimplices E n q).app (op ⦋m⦌)) := fun x x' h => by
  apply (TopCat.toSSetObjEquiv (loopStage (spectrumShift E n) (q + 1)) (op ⦋m⦌)).injective
  refine ContinuousMap.ext fun z => eq_of_evalLast_eq n q _ _ fun t => ?_
  obtain ⟨a, ha⟩ := (Realization.simplexHomeo.{0} m).surjective (z, t)
  obtain ⟨k, p, w, rfl⟩ := SSet.exists_toTopSimplexMap_eq a
  have h' : (Subtype.val ((loopSimplices E n q).app (op ⦋m⦌) x) :
      (Δ[m] ⊗ Δ[1] : SSet.{0}) ⟶ TopCat.toSSet.obj (loopStage (spectrumShift E (n + 1 : ℕ)) q)) =
      Subtype.val ((loopSimplices E n q).app (op ⦋m⦌) x') := congrArg Subtype.val h
  have e := ((loopSimplices_apply n q m x k p w).symm.trans
    (congrArg (fun F : (Δ[m] ⊗ Δ[1] : SSet.{0}) ⟶
      TopCat.toSSet.obj (loopStage (spectrumShift E (n + 1 : ℕ)) q) =>
        TopCat.toSSetObjEquiv _ (op k) (F.app (op k) p) w) h')).trans
    (loopSimplices_apply n q m x' k p w)
  rwa [ha] at e

/-- All simplicial loops come from loops. -/
theorem loopSimplices_surjective (n q m : ℕ) :
    Function.Surjective ((loopSimplices E n q).app (op ⦋m⦌)) := fun g => by
  obtain ⟨G, hend, hG⟩ := exists_map_prism
    (W := loopStage (spectrumShift E (n + 1 : ℕ)) q) GenLoop.const g
  obtain ⟨x, hx⟩ := exists_evalLast_eq n q G hend
  refine ⟨(TopCat.toSSetObjEquiv _ _).symm x, Subtype.ext ?_⟩
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun p => ?_
  induction k using Opposite.rec with | _ k => ?_
  apply (TopCat.toSSetObjEquiv _ (op k)).injective
  refine ContinuousMap.ext fun w => ?_
  refine (loopSimplices_apply n q m _ k p w).trans ?_
  rw [Equiv.apply_symm_apply, hx]
  exact hG k p w

/-- The loops of singular simplices are all the simplicial loops. -/
theorem isIso_loopSimplices (E : SequentialSpectrum.{0}) (n q : ℕ) :
    IsIso (loopSimplices E n q) := by
  have : ∀ k, IsIso ((loopSimplices E n q).app k) := fun k => by
    induction k using Opposite.rec with | _ k => ?_
    induction k using SimplexCategory.rec with | _ m => ?_
    exact (isIso_iff_bijective _).2
      ⟨loopSimplices_injective n q m, loopSimplices_surjective n q m⟩
  exact NatIso.isIso_of_isIso_app _

variable (E)

/-- The base vertex of a stage goes to the base vertex. -/
theorem base_loopSimplices (n q : ℕ) :
    baseVertex E n (q + 1) ≫ loopSimplices E n q = baseLoop (baseVertex E (n + 1) q) := by
  refine loopLevel_hom_ext ?_
  refine (comp_eval _ _).trans ((congrArg (_ ≫ ·) (loopSimplices_eval E n q)).trans ?_)
  refine Eq.trans ?_ (baseLoop_eval _).symm
  ext k ⟨u, e⟩
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  exact evalLast_const E n q _

/-- The point of the value of a loop of dimension zero. -/
def ofStageZero (n : ℕ) : loopStage (spectrumShift E n) 0 ⟶ TopCat.of (E.space n) :=
  TopCat.ofHom ⟨fun γ => γ.1 Fin.elim0, (continuous_eval_const _).comp continuous_subtype_val⟩

/-- The comparison of a stage. -/
def stageHom (q n : ℕ) :
    {φ : TopCat.toSSet.obj (loopStage (spectrumShift E n) q) ⟶
        (stage (singularSpectrum.obj E) q n).1 //
      baseVertex E n q ≫ φ = (stage (singularSpectrum.obj E) q n).2} :=
  match q with
  | 0 => ⟨TopCat.toSSet.map (ofStageZero E n), by
      ext k u
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      rfl⟩
  | q + 1 => ⟨loopSimplices E n q ≫ LoopLevel.map (stageHom q (n + 1)).1 (stageHom q (n + 1)).2,
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (base_loopSimplices E n q))).trans
        (baseLoop_map _ (stageHom q (n + 1)).2)⟩

/-- The comparison of the stages is an isomorphism. -/
theorem isIso_stageHom (q n : ℕ) : IsIso (stageHom E q n).1 :=
  match q with
  | 0 =>
    have : IsIso (ofStageZero E n) :=
      ⟨toStageZero E n, ConcreteCategory.hom_ext _ _ fun γ =>
        GenLoop.ext _ _ fun v => congrArg (DFunLike.coe γ.1) (Subsingleton.elim Fin.elim0 v), rfl⟩
    inferInstanceAs (IsIso (TopCat.toSSet.map (ofStageZero E n)))
  | q + 1 => by
    have := isIso_stageHom q (n + 1)
    have := isIso_loopSimplices E n q
    have hb : (stage (singularSpectrum.obj E) q (n + 1)).2 ≫ inv (stageHom E q (n + 1)).1 =
        baseVertex E (n + 1) q :=
      (IsIso.comp_inv_eq _).2 (stageHom E q (n + 1)).2.symm
    have : IsIso (LoopLevel.map (stageHom E q (n + 1)).1 (stageHom E q (n + 1)).2) :=
      ⟨LoopLevel.map (inv (stageHom E q (n + 1)).1) hb,
        (LoopLevel.map_map _ _ _ hb (IsIso.hom_inv_id _) (Category.comp_id _)).trans
          LoopLevel.map_id,
        (LoopLevel.map_map _ _ hb _ (IsIso.inv_hom_id _) (Category.comp_id _)).trans
          LoopLevel.map_id⟩
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ ‹IsIso (loopSimplices E n q)› this

/-- The suspension of a stage. -/
abbrev susp (n q : ℕ) : TopCat.toSSet.obj (loopStage (spectrumShift E n) q) ⟶
    TopCat.toSSet.obj (loopStage (spectrumShift E n) (q + 1)) :=
  TopCat.toSSet.map (loopStageSucc (spectrumShift E n) q)

/-- The transition of the loop system is the suspension. -/
theorem map_susp (n q : ℕ) :
    (loopSystem (spectrumShift E n)).map (homOfLE q.le_succ) = susp E n q := by
  simp only [loopSystem]
  exact Functor.ofSequence_map_homOfLE_succ _ q

/-- Evaluation commutes with suspension. -/
theorem susp_evalSimplices (n q : ℕ) :
    evalSimplices E n q ≫ susp E (n + 1) q =
      (susp E n (q + 1) ▷ Δ[1]) ≫ evalSimplices E n (q + 1) := by
  ext k p
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  exact (evalLast_suspend E n q _ _).symm

/-- Suspension keeps the base vertices. -/
theorem base_susp (n q : ℕ) : baseVertex E n q ≫ susp E n q = baseVertex E n (q + 1) := by
  ext k x
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  exact (spectrumShift E n).suspendLoop_const q q

/-- The comparisons commute with suspension. -/
theorem stageHom_step (q n : ℕ) :
    (stageHom E q n).1 ≫ (step (singularSpectrum.obj E) q n).1 =
      susp E n q ≫ (stageHom E (q + 1) n).1 :=
  match q with
  | 0 => by
    refine loopLevel_hom_ext ?_
    refine ((comp_eval _ _).trans (congrArg (_ ≫ ·)
      (adjointStructureMap_eval (singularSpectrum.obj E) n))).trans ?_
    refine Eq.trans ?_ ((comp_eval _ _).trans (congrArg (_ ≫ ·)
      ((LoopLevel.comp_map_loopEval _ _ (stageHom E 0 (n + 1)).2).trans
        (congrArg (· ≫ _) (loopSimplices_eval E n 0))))).symm
    ext k ⟨x, e⟩
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    change E.structMap n (intervalWeight e z, _) =
      E.structMap n (_, DFunLike.coe (TopCat.toSSetObjEquiv _ k x z) _)
    refine congrArg (E.structMap n) (Prod.ext ?_ ?_)
    · exact (Fin.snoc_last (α := fun _ : Fin 1 => I) (intervalWeight e z) Fin.elim0).symm
    · exact congrArg (TopCat.toSSetObjEquiv _ k x z).1 (Subsingleton.elim _ _)
  | q + 1 => by
    have hL : loopSimplices E n q ≫ LoopLevel.map (susp E (n + 1) q) (base_susp E (n + 1) q) =
        susp E n (q + 1) ≫ loopSimplices E n (q + 1) := by
      refine loopLevel_hom_ext ?_
      refine ((LoopLevel.comp_map_loopEval _ _ _).trans
        (congrArg (· ≫ _) (loopSimplices_eval E n q))).trans ?_
      exact (susp_evalSimplices E n q).trans
        ((comp_eval _ _).trans (congrArg (_ ≫ ·) (loopSimplices_eval E n (q + 1)))).symm
    have hb : baseVertex E (n + 1) q ≫ susp E (n + 1) q ≫ (stageHom E (q + 1) (n + 1)).1 =
        (stage (singularSpectrum.obj E) (q + 1) (n + 1)).2 :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (base_susp E (n + 1) q))).trans
        (stageHom E (q + 1) (n + 1)).2
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (LoopLevel.map_map _ _ (stageHom E q (n + 1)).2
      (step (singularSpectrum.obj E) q (n + 1)).2 (stageHom_step q (n + 1)) hb)).trans ?_
    refine (congrArg (_ ≫ ·) (LoopLevel.map_map _ _ (base_susp E (n + 1) q)
      (stageHom E (q + 1) (n + 1)).2 rfl hb).symm).trans ?_
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hL)).trans (Category.assoc _ _ _)

/-- The comparison of the sequences of stages. -/
def systemHom (n : ℕ) :
    loopSystem (spectrumShift E n) ⟶ system (singularSpectrum.obj E) n where
  app q := (stageHom E q n).1
  naturality q r h := by
    obtain ⟨h, rfl⟩ : ∃ hle : q ≤ r, homOfLE hle = h := ⟨leOfHom h, Subsingleton.elim _ _⟩
    induction r, h using Nat.le_induction with
    | base =>
      rw [show homOfLE (le_refl q) = 𝟙 q from Subsingleton.elim _ _]
      refine ((congrArg (· ≫ _) ((loopSystem _).map_id q)).trans (Category.id_comp _)).trans ?_
      exact ((congrArg (_ ≫ ·) ((system _ n).map_id q)).trans (Category.comp_id _)).symm
    | succ r h ih =>
      rw [show homOfLE (h.trans r.le_succ) = homOfLE h ≫ homOfLE r.le_succ from
        Subsingleton.elim _ _, Functor.map_comp, Functor.map_comp]
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (map_susp E n r)).trans
        ((stageHom_step E r n).symm.trans
          (congrArg (_ ≫ ·) (trans_succ (singularSpectrum.obj E) n r).symm)))).trans ?_
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ih)).trans (Category.assoc _ _ _)

/-- The comparison of colimits on a stage. -/
theorem ι_systemHom (q n : ℕ) :
    colimit.ι (loopSystem (spectrumShift E n)) q ≫ colimMap (systemHom E n) =
      (stageHom E q n).1 ≫ incl (singularSpectrum.obj E) q n :=
  ι_colimMap _ q

/-- The comparisons and the structure maps. -/
theorem rungMap_colimMap (q n : ℕ) :
    rungMap E n q ≫ colimMap (systemHom E (n + 1)) =
      ((colimit.ι (loopSystem (spectrumShift E n)) q ≫ colimMap (systemHom E n)) ▷ Δ[1]) ≫
        (adjoint (singularSpectrum.obj E) n ▷ Δ[1]) ≫ loopEval := by
  let X := singularSpectrum.obj E
  have h₁ : (stageHom E q n).1 ≫ incl X q n ≫ adjoint X n =
      susp E n q ≫ loopSimplices E n q ≫
        LoopLevel.map ((stageHom E q (n + 1)).1 ≫ incl X q (n + 1))
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (stageHom E q (n + 1)).2).trans (base_incl X q (n + 1)))) := by
    refine (congrArg (_ ≫ ·) (incl_adjoint X q n)).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ _) (stageHom_step E q n)).trans ((Category.assoc _ _ _).trans ?_)
    refine congrArg (susp E n q ≫ ·) ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) (LoopLevel.map_map _ _ (stageHom E q (n + 1)).2
      (base_incl X q (n + 1)) rfl _)
  refine Eq.trans ?_ ((congrArg (fun φ => (φ ▷ Δ[1]) ≫ _) (ι_systemHom E q n)).trans
    ((comp_eval _ _).symm.trans (congrArg (fun φ => (φ ▷ Δ[1]) ≫ loopEval)
      ((Category.assoc _ _ _).trans h₁)))).symm
  refine Eq.trans ?_ ((comp_eval _ _).trans (congrArg (_ ≫ ·)
    ((LoopLevel.comp_map_loopEval _ _ _).trans
      (congrArg (· ≫ _) (loopSimplices_eval E n q))))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (ι_systemHom E q (n + 1))))).trans ?_)
  exact congrArg (fun φ => (φ ▷ Δ[1]) ≫ _) (map_susp E n q)

/-- The comparison of the stabilisations. -/
def hom : stabilisation.spectrum E ⟶ SimplicialStabilisation.spectrum (singularSpectrum.obj E) :=
  SSet.Spectrum.Hom.mk (fun n => colimMap (systemHom E n))
    (fun n => by
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (ι_systemHom E 0 n))).trans ?_
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (stageHom E 0 n).2))
    (fun n => by
      ext k ⟨y, e⟩
      obtain ⟨q, x, rfl⟩ := exists_eq_ι_infiniteLoop y
      change (colimMap (systemHom E (n + 1))).app k (structureFun n k _ e) = _
      rw [structureFun_ι]
      exact congrArg (fun φ => φ.app k (x, e)) (rungMap_colimMap E q n))

/-- The map of a stage of loops of a map of spectra. -/
abbrev stageOf {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') (q n : ℕ) :
    TopCat.toSSet.obj (loopStage (spectrumShift E n) q) ⟶
      TopCat.toSSet.obj (loopStage (spectrumShift E' n) q) :=
  TopCat.toSSet.map (loopStageMap (spectrumShiftMap f n) q)

/-- A map of spectra keeps the base vertices of the stages. -/
theorem base_stageOf {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') (q n : ℕ) :
    baseVertex E n q ≫ stageOf f q n = baseVertex E' n q := by
  ext k x
  apply (TopCat.toSSetObjEquiv _ k).injective
  ext z : 1
  exact GenLoop.ext _ _ fun _ => f.app_base _

/-- The comparisons of stages are natural. -/
theorem stageHom_naturality {E E' : SequentialSpectrum.{0}} (f : E ⟶ E') (q n : ℕ) :
    stageOf f q n ≫ (stageHom E' q n).1 =
      (stageHom E q n).1 ≫ (stageMap (singularSpectrum.map f) q n).1 :=
  match q with
  | 0 => by
    ext k x
    apply (TopCat.toSSetObjEquiv _ k).injective
    ext z : 1
    rfl
  | q + 1 => by
    have hL : stageOf f (q + 1) n ≫ loopSimplices E' n q =
        loopSimplices E n q ≫ LoopLevel.map (stageOf f q (n + 1)) (base_stageOf f q (n + 1)) := by
      refine loopLevel_hom_ext ?_
      refine ((comp_eval _ _).trans (congrArg (_ ≫ ·) (loopSimplices_eval E' n q))).trans ?_
      refine Eq.trans ?_ ((LoopLevel.comp_map_loopEval _ _ _).trans
        (congrArg (· ≫ _) (loopSimplices_eval E n q))).symm
      ext k ⟨x, e⟩
      apply (TopCat.toSSetObjEquiv _ k).injective
      ext z : 1
      refine GenLoop.ext _ _ fun v => ?_
      have hc : ∀ {a b : ℕ} (h : a = b) (w : E.space a),
          SequentialSpectrum.Hom.app f b (castSpace E h w) =
            castSpace E' h (SequentialSpectrum.Hom.app f a w) := by
        rintro a _ rfl w
        rfl
      exact (hc _ _).symm
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hL)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg (_ ≫ ·) ?_
    have hb : baseVertex E (n + 1) q ≫ (stageHom E q (n + 1)).1 ≫
        (stageMap (singularSpectrum.map f) q (n + 1)).1 =
        (stage (singularSpectrum.obj E') q (n + 1)).2 :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (stageHom E q (n + 1)).2)).trans
        (stageMap (singularSpectrum.map f) q (n + 1)).2
    exact (LoopLevel.map_map _ _ (base_stageOf f q (n + 1)) (stageHom E' q (n + 1)).2
      (stageHom_naturality f q (n + 1)) hb).trans
      (LoopLevel.map_map _ _ (stageHom E q (n + 1)).2
        (stageMap (singularSpectrum.map f) q (n + 1)).2 rfl hb).symm

end stabilisationBridge

open stabilisationBridge in
/-- The **comparison of the stabilisations**: from that of a spectrum to that of its singular
complex, natural in the spectrum. -/
def stabilisationBridge : stabilisation ⟶ singularSpectrum ⋙ SimplicialStabilisation.functor where
  app := hom
  naturality E E' f := SSet.Spectrum.Hom.ext (funext fun n => by
    change colimMap (loopSystemMap (spectrumShiftMap f n)) ≫ colimMap (systemHom E' n) =
      colimMap (systemHom E n) ≫
        colimMap (SimplicialStabilisation.systemMap (singularSpectrum.map f) n)
    refine colimit.hom_ext fun q => ?_
    refine ((ι_colimMap_assoc _ q _).trans (congrArg (_ ≫ ·) (ι_colimMap _ q))).trans ?_
    refine Eq.trans ?_ ((ι_colimMap_assoc _ q _).trans (congrArg (_ ≫ ·) (ι_colimMap _ q))).symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (stageHom_naturality f q n)).trans (Category.assoc _ _ _)))

/-- The comparison is an isomorphism at every level. -/
theorem isIso_stabilisationBridge_app (E : SequentialSpectrum.{0}) (n : ℕ) :
    IsIso ((stabilisationBridge.app E).app n) := by
  have : ∀ q, IsIso ((stabilisationBridge.systemHom E n).app q) :=
    fun q => stabilisationBridge.isIso_stageHom E q n
  have : IsIso (stabilisationBridge.systemHom E n) := NatIso.isIso_of_isIso_app _
  change IsIso (colimMap (stabilisationBridge.systemHom E n))
  exact inferInstanceAs (IsIso (colim.map (stabilisationBridge.systemHom E n)))

/-- The stabilisation is an Ω-spectrum, strictly. -/
theorem isIso_adjointStructureMap_stabilisation (E : SequentialSpectrum.{0}) (n : ℕ) :
    IsIso ((stabilisation.obj E).adjointStructureMap n) := by
  let Q : SSet.Spectrum.{0} := SimplicialStabilisation.spectrum (singularSpectrum.obj E)
  let f : stabilisation.obj E ⟶ Q := stabilisationBridge.app E
  have hf : ∀ k, IsIso (f.app k) := isIso_stabilisationBridge_app E
  have h := SimplicialStabilisation.adjointStructureMap_naturality f n
  have hb : Q.base (n + 1) ≫ inv (f.app (n + 1)) = (stabilisation.obj E).base (n + 1) :=
    (IsIso.comp_inv_eq _).2 (f.base (n + 1)).symm
  have : IsIso (LoopLevel.map (f.app (n + 1)) (f.base (n + 1))) :=
    ⟨LoopLevel.map (inv (f.app (n + 1))) hb,
      (LoopLevel.map_map _ _ _ hb (IsIso.hom_inv_id _) (Category.comp_id _)).trans
        LoopLevel.map_id,
      (LoopLevel.map_map _ _ hb _ (IsIso.inv_hom_id _) (Category.comp_id _)).trans
        LoopLevel.map_id⟩
  have := SimplicialStabilisation.isIso_adjointStructureMap (singularSpectrum.obj E) n
  have : IsIso (f.app n ≫ Q.adjointStructureMap n) := IsIso.comp_isIso
  rw [h] at this
  exact IsIso.of_isIso_comp_right _ (LoopLevel.map (f.app (n + 1)) (f.base (n + 1)))

/-- The comparison carries the unit to the unit. -/
theorem stabilisationUnit_bridge (E : SequentialSpectrum.{0}) :
    stabilisationUnit.app E ≫ stabilisationBridge.app E =
      SimplicialStabilisation.unitNat.app (singularSpectrum.obj E) :=
  SSet.Spectrum.Hom.ext (funext fun n => by
    refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (stabilisationBridge.ι_systemHom E 0 n))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (TopCat.toSSet.map_comp _ _).symm)).trans ?_
    exact (congrArg (· ≫ _) (TopCat.toSSet.map_id _)).trans (Category.id_comp _))

end CobordismProgram
