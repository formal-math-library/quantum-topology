/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Theory.StateSum
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.Projection
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.TuraevViro.TrivialGroup
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Transport
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.CylinderDouble
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.MarkValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionTransfer

/-!
# The rim functionals of a collar exterior span

When an exterior of the graph of a filling is the product of the surface with an interval, its
system doubled along the incoming end fills the cylinder over the surface.  So each column of the
idempotent of the mark is a vector of the exterior with the transfer functional of the mirror
copy for the weight of the rim, and the vectors with all rim functionals span the space of the
surface.

## Main results

* `FurtherProofs.HQFTComparison.span_markProj_rimFunctional_eq_top`: the vectors span.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior StateSum Matrix
open scoped Manifold ContDiff unitInterval

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- A constant track before a path is that path. -/
theorem trans_cast_homotopic_of_const {X : Type*} [TopologicalSpace X] {x : X} {Y : Type*}
    {g : Y → X} (η : ∀ p, Path (g p) x) {a b : Y} (hab : a = b) {c : X} (p : Path c (g a))
    (hp : ∀ u, p u = c) (e : g b = c) : ((p.trans (η a)).cast e rfl).Homotopic (η b) := by
  subst hab
  subst e
  obtain rfl : p = Path.refl _ := Path.ext (funext hp)
  exact ⟨Path.Homotopy.reflTrans (η a)⟩

/-- A sum sees a functional at values that are the default off the middles only. -/
theorem systemSumWith_congr_default {W : Type} [TopologicalSpace W] {A : Set W}
    (T : TetraSystem W A) {G : Type*} [Group G] (ρ : PathDegree W G) {k : Type*} [Field k]
    {J I₀ : Type*} [Nonempty J] [Nonempty I₀] (gp gn : TetWeights k J I₀) (col : G → Finset J)
    (st : J → J → J → Finset I₀) (d : J → k) (c : k) {Φ Ψ : (W → J) → (W → I₀) → k}
    (h : ∀ χ s, (∀ x ∉ T.edgeCentres, χ x = Classical.arbitrary J) →
      (∀ x ∉ T.faceCentres, s x = Classical.arbitrary I₀) → Φ χ s = Ψ χ s) :
    systemSumWith ρ T gp gn col st d c Φ = systemSumWith ρ T gp gn col st d c Ψ := by
  unfold systemSumWith
  refine congrArg _ (assignSum_congr fun χ _ hχ => ?_)
  refine congrArg _ (assignSum_congr fun s _ hs => ?_)
  rw [h χ s hχ hs]

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S' : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G}
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) {n : G → ℕ}
  {S : ∀ a, Fin (n a) → C} (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))

/-- **The vectors of a product exterior with all rim functionals span** the space of the
surface. -/
theorem span_markProj_rimFunctional_eq_top
    [Nonempty (Reps.ofFamily hγ n S hS).Label]
    (hD : PivotalCategoryB.categoryDim k (S 1) ≠ 0)
    (L : TransportLaws.{0} φ (Reps.ofFamily hγ n S hS))
    (U : UnionLaws.{0} φ (Reps.ofFamily hγ n S hS)) {P : Filling S' φ}
    {r : GraphRim P (Reps.ofFamily hγ n S hS)} (E : ExteriorSystem r)
    [ConnectedSpace E.exterior.cob.xBase₁.M]
    (h : E.exterior.cob.xBase₁.M × I ≃ₜ E.exterior.cob.W)
    (h₁ : ∀ m, h (m, 0) = E.exterior.cob.incl₁ m)
    (h₀ : ∀ m (s : I), h (m, s) ∈ range E.exterior.cob.incl₀ ↔ (s : ℝ) = 1) :
    Submodule.span k {y : (L.kernel U).theory.space E.exterior.cob.xBase₁ |
      ∃ Φ : (P.bare.W → (Reps.ofFamily hγ n S hS).Label) → (P.bare.W → ℕ) → k,
        IsRimFunctional (frontier (graphBody P.graph)) Φ ∧
        y = (L.kernel U).markProj E.mark fun c =>
          systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system
            (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
            (Reps.ofFamily hγ n S hS).labelsOfDegree
            (fun a b e => Finset.range ((Reps.ofFamily hγ n S hS).rank a b e))
            (Reps.ofFamily hγ n S hS).weight
            (PivotalCategoryB.categoryDim k ((Reps.ofFamily hγ n S hS).S 1)) fun χ s =>
              Φ (extend E.exterior.place χ fun _ => Classical.arbitrary _)
                  (extend E.exterior.place s fun _ => 0) *
                E.markIndicator c χ s} = ⊤ := by
  classical
  let R := Reps.ofFamily hγ n S hS
  let cob := E.exterior.cob
  let m := E.mark
  let Z := cob.xBase₁.cylinderCobordism
  let place := E.exterior.place
  have hplace : Injective place := E.exterior.isClosedEmbedding.injective
  obtain ⟨F, hF⟩ := L.toCollarLaws.exists_cylValue_eq_idem m
  -- the double
  obtain ⟨V, e, hp₁, hp₂, hV, hVo, hVf⟩ := exists_cylinderDouble h h₁ h₀ E.isGlued E.isOriented
    (m := m) (fun t => E.freeFaces_eq.ge (Or.inr ⟨t, rfl⟩))
    (fun f hf => (E.freeFaces_eq.le hf).imp
      (fun ⟨i, hi⟩ w => by
        obtain ⟨z, hz, e⟩ := E.exterior.image_incl₀.ge (r.face_mem i w)
        exact hplace (e.trans (hi w).symm) ▸ hz)
      fun ⟨t, ht⟩ => ⟨t, ht.symm⟩)
    F.isFundamentalCycle
  let top := cylinderTop h
  let bot := cylinderBot h
  let fold := cylinderFold h
  have htop : ∀ m', top (cob.incl₁ m') = Z.incl₁ m' := fun m' =>
    (congrArg top (h₁ m').symm).trans (cylinderTop_apply_zero h m')
  have hbot : ∀ m', bot (cob.incl₁ m') = Z.incl₀ m' := fun m' =>
    (congrArg bot (h₁ m').symm).trans (cylinderBot_apply_zero h m')
  have hmeet : ∀ {p q}, top p = bot q → p = q ∧ p ∈ range cob.incl₀ := fun {p q} hpq => by
    obtain ⟨hpq', hlev⟩ := eq_of_cylinderTop_eq_cylinderBot h hpq
    refine ⟨hpq', ?_⟩
    have := (h₀ (h.symm p).1 (h.symm p).2).2 hlev
    rwa [Prod.mk.eta, h.apply_symm_apply] at this
  -- the degrees
  let g : C(Z.W, X) := cob.charMap.comp fold
  let H : Z.charMap.Homotopy g :=
    { toFun := fun q => cob.charMap
        (h ((cylinderCoords q.2).2, q.1 * foldLevel (cylinderCoords q.2).1))
      continuous_toFun := cob.charMap.continuous.comp (h.continuous.comp
        ((cylinderCoords.continuous.comp continuous_snd).snd.prodMk
          (Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (continuous_foldLevel.comp
              (cylinderCoords.continuous.comp continuous_snd).fst))) _)))
      map_zero_left := fun q => by
        rw [zero_mul, h₁]
        rfl
      map_one_left := fun q => by
        rw [one_mul]
        rfl }
  let η : ∀ q, Path (Z.charMap q) x := fun q => (H.evalAt q).trans (E.path (fold q))
  have hdeg : holonomyDegree φ g (fun q => E.path (fold q)) = pathsDegree φ Z.charMap η :=
    (holonomyDegree_eq_of_homotopy H η (fun q => E.path (fold q))
      fun q => Path.Homotopic.refl _).symm
  have hρ : ∀ (i : C(cob.W, Z.W)), (∀ w, fold (i w) = w) → ∀ {a b : cob.W} (p : Path a b),
      (holonomyDegree φ cob.charMap E.path).deg p =
        (pathsDegree φ Z.charMap η).deg (p.map i.continuous) := fun i hi a b p => by
    rw [← hdeg]
    exact deg_holonomyDegree_map i g cob.charMap (fun w => congrArg cob.charMap (hi w))
      (fun q => E.path (fold q)) E.path (fun w => path_cast_congr E.path (hi w).symm) p
  have hη : ∀ (t : Icc (0 : ℝ) 1), foldLevel t = 0 → ∀ v,
      ∃ e : cob.xBase₁.charMap (m.T.vertex v) = Z.charMap (cob.xBase₁.slice t (m.T.vertex v)),
        ((η (cob.xBase₁.slice t (m.T.vertex v))).cast e rfl).Homotopic (m.path v) :=
    fun t ht v => by
      have hfold : fold (cob.xBase₁.slice t (m.T.vertex v)) = cob.incl₁ (m.T.vertex v) := by
        show h (m.T.vertex v, foldLevel t) = _
        rw [ht]
        exact h₁ _
      refine ⟨rfl, Path.Homotopic.trans ?_ (E.path_mark v)⟩
      refine trans_cast_homotopic_of_const E.path hfold
        (H.evalAt (cob.xBase₁.slice t (m.T.vertex v))) (fun u => ?_) _
      show cob.charMap (h (m.T.vertex v, u * foldLevel t)) = _
      rw [ht, mul_zero, h₁]
      rfl
  have hzero : ∀ t : Icc (0 : ℝ) 1, (t : ℝ) = 0 ∨ (t : ℝ) = 1 → foldLevel t = 0 :=
    fun t ht => Subtype.ext (by
      show min (2 * (t : ℝ)) (2 - 2 * t) = 0
      rcases ht with e | e <;> rw [e] <;> norm_num)
  have hη₀ := hη ⊥ (hzero _ (Or.inl rfl))
  have hη₁ := hη ⊤ (hzero _ (Or.inr rfl))
  -- the two functionals of the double
  let b : cob.W → R.Label := fun _ => Classical.arbitrary R.Label
  let b' : cob.W → ℕ := fun _ => Classical.arbitrary ℕ
  let Ψ : m.Col φ R → (cob.W → R.Label) → (cob.W → ℕ) → k := fun c χ s =>
    E.markIndicator c (E.system.edgeCentres.piecewise χ b) (E.system.faceCentres.piecewise s b')
  have hΨ : ∀ c ⦃χ χ' s s'⦄, EqOn χ χ' ↑E.system.edgeCentres →
      EqOn s s' ↑E.system.faceCentres → Ψ c χ s = Ψ c χ' s' := fun c χ χ' s s' he hf => by
    refine congrArg₂ (E.markIndicator c) (funext fun p => ?_) (funext fun p => ?_)
    · by_cases hp : p ∈ E.system.edgeCentres <;> simp [hp]
      exact he hp
    · by_cases hp : p ∈ E.system.faceCentres <;> simp [hp]
      exact hf hp
  have hout : ∀ (A : Finset cob.W) (i : C(cob.W, Z.W)) p, i = top ∨ i = bot → p ∉ A →
      i p ∉ A.image top ∪ A.image bot := by
    intro A i p hi hp hm
    obtain ⟨q, hq, e⟩ | ⟨q, hq, e⟩ :=
      (Finset.mem_union.1 hm).imp Finset.mem_image.1 Finset.mem_image.1 <;> rcases hi with rfl | rfl
    · exact hp (injective_cylinderTop h e ▸ hq)
    · exact hp ((hmeet e).1 ▸ hq)
    · exact hp ((hmeet e.symm).1 ▸ hq)
    · exact hp (injective_cylinderBot h e ▸ hq)
  obtain ⟨hE, hFc, -⟩ := image_union_eq e (fun _ => rfl) (fun _ => rfl) hp₁ hp₂
  let wgt : m.Col φ R → k := fun c =>
    gradedWeight hS m.T (m.colEquivGraded hγ hS (α := fun e => (m.deg φ e.1.1 e.1.2)⁻¹)
      (fun _ => (inv_inv _).symm) c)
  let Φ : m.Col φ R → (P.bare.W → R.Label) → (P.bare.W → ℕ) → k := fun c χ s =>
    transferFunctional E.system (mirror E.system) top bot
      (holonomyDegree φ cob.charMap E.path) R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) (Ψ c) (χ ∘ place) (s ∘ place)
  have hΦ : ∀ c, IsRimFunctional (frontier (graphBody P.graph)) (Φ c) := by
    intro c χ χ' s s' he hf
    have hfr : ∀ {A : Finset cob.W} {p}, top p ∈ A.image bot →
        place p ∈ frontier (graphBody P.graph) := fun {A p} hp => by
      obtain ⟨q, -, e⟩ := Finset.mem_image.1 hp
      exact E.exterior.image_incl₀ ▸ mem_image_of_mem _ (hmeet e.symm).2
    exact transferFunctional_congr _ _ _ _ _ _ (injective_cylinderTop h) _
      (fun p _ hp => he (hfr hp)) fun p _ hp => hf (hfr hp)
  -- the sum of the double is the value of the filling
  have hsum : ∀ c₀ c₁ : m.Col φ R,
      systemSumWith (holonomyDegree φ cob.charMap E.path) E.system R.gp R.gn R.labelsOfDegree
          (fun a b e => Finset.range (R.rank a b e)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1))
          (fun χ s => Φ c₀ (extend place χ fun _ => Classical.arbitrary _)
              (extend place s fun _ => 0) * E.markIndicator c₁ χ s) =
        F.value φ R c₁ c₀ * wgt c₀ := by
    intro c₀ c₁
    refine Eq.trans ?_ (systemSumWith_markFrozen φ hγ hS rfl hD η hη₀ hη₁ hV hVo hVf F c₀ c₁)
    refine Eq.symm (Eq.trans (systemSumWith_congr_default V _ _ _ _ _ _ _
      (Ψ := fun χ s => Ψ c₁ (χ ∘ top) (s ∘ top) * Ψ c₀ (χ ∘ bot) (s ∘ bot))
      fun χ s hχ hs => ?_) ?_)
    · have hcl : ∀ i, i = top ∨ i = bot →
          E.system.edgeCentres.piecewise (χ ∘ i) b = χ ∘ i ∧
            E.system.faceCentres.piecewise (s ∘ i) b' = s ∘ i := fun i hi =>
        ⟨piecewise_eq_left fun p hp => hχ (i p) fun hm => hout _ i p hi hp (hE ▸ hm),
          piecewise_eq_left fun p hp => hs (i p) fun hm => hout _ i p hi hp (hFc ▸ hm)⟩
      obtain ⟨e₁, e₁'⟩ := hcl top (Or.inl rfl)
      obtain ⟨e₂, e₂'⟩ := hcl bot (Or.inr rfl)
      simp only [Ψ, e₁, e₁', e₂, e₂', markFrozen, IsMarkValue, ExteriorSystem.markIndicator,
        Function.comp_apply, cob, htop, hbot]
      rw [ite_zero_mul_ite_zero, one_mul]
      congr 1
    rw [systemSumWith_union_transfer R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (S 1)) e (fun _ => rfl) (fun _ => rfl) hp₁ hp₂ hV
      (hρ top (cylinderFold_cylinderTop h)) (hρ bot (cylinderFold_cylinderBot h)) hD
      (fun _ j _ => weight_ne_zero R hγ j) (hΨ c₁) (hΨ c₀)]
    refine systemSumWith_congr_default _ _ _ _ _ _ _ _ fun χ s hχ hs => ?_
    simp only [Φ, Ψ, piecewise_eq_left (g := b) hχ, piecewise_eq_left (g := b') hs]
    refine (mul_comm _ _).trans (congrArg (fun z => z * E.markIndicator c₁ χ s) ?_)
    congr 1 <;> exact funext fun p => (hplace.extend_apply _ _ p).symm
  -- the columns span
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨v₀, rfl⟩ := (L.kernel U).markProj_surjective m y
  let v : m.Col φ R → k := v₀
  let col : m.Col φ R → m.Col φ R → k := fun c₀ c₁ =>
    systemSumWith (holonomyDegree φ cob.charMap E.path) E.system R.gp R.gn R.labelsOfDegree
      (fun a b e => Finset.range (R.rank a b e)) R.weight
      (PivotalCategoryB.categoryDim k (R.S 1)) fun χ s =>
        Φ c₀ (extend place χ fun _ => Classical.arbitrary _) (extend place s fun _ => 0) *
          E.markIndicator c₁ χ s
  have hcol : m.idem φ R *ᵥ v = ∑ c₀, (v c₀ * (wgt c₀)⁻¹) • col c₀ := by
    funext c₁
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    have hw : wgt c₀ ≠ 0 := gradedWeight_ne_zero hS hγ hD m.T _
    show m.idem φ R c₁ c₀ * v c₀ = v c₀ * (wgt c₀)⁻¹ * col c₀ c₁
    rw [show col c₀ c₁ = m.idem φ R c₁ c₀ * wgt c₀ from
      (hsum c₀ c₁).trans (congrArg (· * wgt c₀) (congrFun (congrFun hF c₁) c₀))]
    field_simp
  let z : m.Col φ R → (L.kernel U).theory.space E.exterior.cob.xBase₁ := fun c₀ =>
    (L.kernel U).markProj m (col c₀)
  let y₀ : (L.kernel U).theory.space E.exterior.cob.xBase₁ := (L.kernel U).markProj m v
  have key : y₀ = ∑ c₀, (v c₀ * (wgt c₀)⁻¹) • z c₀ :=
    (L.markProj_idem_mulVec U m v).symm.trans ((congrArg _ hcol).trans
      ((map_sum _ _ _).trans (Finset.sum_congr rfl fun c₀ _ => map_smul _ _ _)))
  show y₀ ∈ _
  rw [key]
  exact Submodule.sum_mem _ fun c₀ _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Φ c₀, hΦ c₀, rfl⟩)

end FurtherProofs.HQFTComparison

end
