/-
The box product of two suspension spectra.
-/
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Universal

/-!
# The box product of two suspension spectra

For compactly generated weak Hausdorff spaces `A` and `B`, the box product of the suspension spectra
is the suspension spectrum of the compactly generated product of `A` and `B`.  For discrete `A` and
`B` this is the set `A × B`.

## Main definitions

* `suspensionPairing`: the pairing `(v ∧ a, w ∧ b) ↦ (v, w) ∧ f a b`.
* `suspensionIso`: the box product of two suspension spectra.
* `discreteIso`: the case of discrete spaces.
-/

open CategoryTheory KTop OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.BoxProduct

section Spheres

theorem sphereMul_infty {V W : Type} (v : OnePoint V) :
    OnePoint.sphereMul v (∞ : OnePoint W) = ∞ := by
  cases v <;> rfl

variable {V W V' W' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem sphereMul_sphereAct (v : OnePoint V) (w : OnePoint W) (f : OrthogonalEmbeddingSpace V V')
    (g : OrthogonalEmbeddingSpace W W') :
    OnePoint.sphereMul (sphereAct v f) (sphereAct w g) =
      sphereAct (OnePoint.sphereMul v w) (f.lpSum g) := by
  cases v <;> cases w <;> cases f <;> cases g <;> rfl

theorem continuous_sphereMul :
    Continuous fun p : OnePoint V × OnePoint W => OnePoint.sphereMul p.1 p.2 := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ V W
  refine continuous_onePoint_prod_of_proper e.symm.continuous (fun _ _ => rfl) (fun _ => rfl)
    sphereMul_infty fun K hK => ?_
  have h₁ := hK.image (continuous_fst.comp e.continuous)
  have h₂ := hK.image (continuous_snd.comp e.continuous)
  exact ⟨_, _, h₁.isClosed, h₁, h₂.isClosed, h₂, fun v w h => ⟨⟨_, h, rfl⟩, ⟨_, h, rfl⟩⟩⟩

/-- The two forms of the action of `O(V, W)` on spheres agree. -/
theorem toSphereMap_eq (f : OrthogonalEmbeddingSpace V W) (v : OnePoint V) :
    f.toSphereMap v = sphereAct v f := by
  cases v <;> cases f <;> rfl

end Spheres

section Zero

variable (O V : LinearIsometryEquivCat.{0}) {W : LinearIsometryEquivCat.{0}}
  [Subsingleton O.carrier]

/-- For a zero-dimensional space `O`, the bundle over the embeddings of `O` in `V` is `V`. -/
def complementHomeomorph : V.carrier ≃ₜ OrthogonalComplementBundle O.carrier V.carrier where
  toFun v := ⟨(0, v), fun x => by rw [Subsingleton.elim x 0]; simp, fun x => by simp⟩
  invFun p := p.1.2
  right_inv _ := Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

/-- For a zero-dimensional space `O`, the homeomorphism of `S^V` with `O(O, V)`. -/
def fromZero : OnePoint V.carrier ≃ₜ OrthogonalEmbeddingSpace O.carrier V.carrier :=
  (complementHomeomorph O V).onePointCongr

variable {V}

theorem fromZero_sphereAct (v : OnePoint V.carrier)
    (f : OrthogonalEmbeddingSpace V.carrier W.carrier) :
    fromZero O W (sphereAct v f) = (fromZero O V v).comp f := by
  cases v <;> cases f
  case coe.some =>
    exact congrArg OnePoint.some (Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl))
  all_goals rfl

theorem sphereAct_fromZero (v : OnePoint V.carrier) :
    sphereAct ((0 : O.carrier) : OnePoint O.carrier) (fromZero O V v) = v := by
  cases v
  · rfl
  · exact congrArg OnePoint.some (zero_add _)

end Zero

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- The pairing `(v ∧ a, w ∧ b) ↦ (v, w) ∧ f a b` of suspension spectra. -/
def suspensionPairing [IsGeneratedBy KTest.{0} A] [IsGeneratedBy KTest.{0} B] {f : A → B → C}
    (hf : KContinuous.{0} fun p : A × B => f p.1 p.2) :
    Pairing (suspension A) (suspension B) (suspension C) where
  toFun _ _ := OrthogonalSmash.smashPlusMap OnePoint.sphereMul (fun _ => rfl) sphereMul_infty f
  kContinuous_toFun _ _ :=
    OrthogonalSmash.kContinuous_smashPlusMap _ _ continuous_sphereMul hf
  toFun_act τ τ' := Quot.ind fun p => Quot.ind fun q =>
    congrArg (Quot.mk _) (Prod.ext (sphereMul_sphereAct p.1 q.1 τ τ') rfl)

/-- The morphism `Σ^∞ A₊ ⟶ Z` of a map `A → Z(O)`, `O` zero-dimensional. -/
def suspensionDesc {Z : CoordinateFreeOrthogonalSpectrum.{0}} (O : LinearIsometryEquivCat.{0})
    [Subsingleton O.carrier] (z : C(A, Z.X O)) : suspension A ⟶ Z where
  f V := Quot.lift (fun q => Sum.elim (fun a => Z.act O V (z a) (fromZero O V q.1))
    (fun _ => Z.base V) q.2) fun q q' h => by
      have e : ∀ r : OnePoint V.carrier × (A ⊕ Unit), (r.1 = ∞ ∨ r.2 = .inr ()) →
          Sum.elim (fun a => Z.act O V (z a) (fromZero O V r.1)) (fun _ => Z.base V) r.2 =
            Z.base V := by
        rintro ⟨v, a | a⟩ (rfl | h)
        exacts [Z.act_infty _ _ _, (Sum.inl_ne_inr h).elim, rfl, rfl]
      exact (e q h.1).trans (e q' h.2).symm
  continuous_f V := by
    refine continuous_quot_lift _ ?_
    rw [← Homeomorph.prodSumDistrib.symm.comp_continuous_iff']
    exact continuous_sum_dom.2 ⟨(Z.continuous_act O V).comp
      ((z.continuous.comp continuous_snd).prodMk ((fromZero O V).continuous.comp continuous_fst)),
        continuous_const⟩
  f_base _ := rfl
  f_act V W := Quot.ind fun ⟨v, a⟩ g => by
    rcases a with a | a
    · exact (congrArg (Z.act O W (z a)) (fromZero_sphereAct O v g)).trans
        (Z.act_comp _ _ _ _ _ _).symm
    · exact (Z.act_base V W g).symm

instance subsingleton_realSum : Subsingleton (realSum 0 0).carrier :=
  (WithLp.equiv 2 (EuclideanSpace ℝ (Fin 0) × EuclideanSpace ℝ (Fin 0))).subsingleton

theorem lpSum_fromZero {d e : ℕ} (v : OnePoint (real d).carrier) (w : OnePoint (real e).carrier) :
    (fromZero (real 0) (real d) v).lpSum (fromZero (real 0) (real e) w) =
      fromZero (realSum 0 0) (realSum d e) (OnePoint.sphereMul v w) := by
  cases v <;> cases w
  case coe.coe =>
    exact congrArg OnePoint.some (Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl))
  all_goals rfl

/-- The point `0 ∧ a` of the level of a suspension spectrum at `ℝ⁰`. -/
abbrev unitPoint (a : A) : (suspension A).X (real 0) :=
  point ((0 : (real 0).carrier) : OnePoint (real 0).carrier) a

theorem act_unitPoint (a : A) {d : ℕ} (v : OnePoint (real d).carrier) :
    (suspension A).act (real 0) (real d) (unitPoint a) (fromZero _ _ v) = point v a :=
  congrArg (Quot.mk _) (Prod.ext (sphereAct_fromZero (real 0) v) rfl)

theorem boxPairing_point {d e : ℕ} (v : OnePoint (real d).carrier) (w : OnePoint (real e).carrier)
    (a : A) (b : B) : (suspension A).boxPairing (suspension B) (point v a) (point w b) =
      ((suspension A).boxProductSpectrum (suspension B)).act (realSum 0 0) (realSum d e)
        ((suspension A).boxPairing (suspension B) (unitPoint a) (unitPoint b))
          (fromZero _ _ (OnePoint.sphereMul v w)) := by
  rw [← lpSum_fromZero, ← act_unitPoint a v, ← act_unitPoint b w]
  exact (universalPairing _ _).toFun_act _ _ _ _

section Product

variable [IsGeneratedBy KTest.{0} A] [IsGeneratedBy KTest.{0} B] [IsGeneratedBy KTest.{0} C]
  [WeakHausdorffSpace.{0} C] (e : C ≃ A × B)

/-- The morphism `[φ, v ∧ a, w ∧ b] ↦ φ (v, w) ∧ (a, b)`. -/
def toSuspension (he' : KContinuous.{0} e.symm) :
    (suspension A).boxProductSpectrum (suspension B) ⟶ suspension C :=
  boxDesc (suspensionPairing (f := fun a b => e.symm (a, b)) he')

/-- The morphism `v ∧ (a, b) ↦ [v, 0 ∧ a, 0 ∧ b]`. -/
def fromSuspension (he : Continuous e) :
    suspension C ⟶ (suspension A).boxProductSpectrum (suspension B) :=
  suspensionDesc (realSum 0 0) ⟨fun c => (suspension A).boxPairing (suspension B)
    (unitPoint (e c).1) (unitPoint (e c).2), (IsGeneratedBy.continuous_iff KTest.{0} _).2 fun _ g =>
      (universalPairing _ _).kContinuous_toFun 0 0
        ⟨fun k => (unitPoint (e (g k)).1, unitPoint (e (g k)).2),
          (continuous_point.comp (continuous_const.prodMk (he.comp g.continuous).fst)).prodMk
            (continuous_point.comp (continuous_const.prodMk (he.comp g.continuous).snd))⟩⟩

theorem toSuspension_boxPairing (he' : KContinuous.{0} e.symm) {n m : ℕ}
    (v : OnePoint (real n).carrier) (w : OnePoint (real m).carrier) (a : A) (b : B) :
    (toSuspension e he').f (realSum n m)
      ((suspension A).boxPairing (suspension B) (point v a) (point w b)) =
        point (OnePoint.sphereMul v w) (e.symm (a, b)) :=
  boxDesc_boxPairing _ _ _

/-- For compactly generated weak Hausdorff spaces `A` and `B` with the compactly generated product
`C`, the box product of the suspension spectra of `A` and `B` is that of `C`. -/
def suspensionIso (he : Continuous e) (he' : KContinuous.{0} e.symm) :
    (suspension A).boxProductSpectrum (suspension B) ≅ suspension C where
  hom := toSuspension e he'
  inv := fromSuspension e he
  hom_inv_id := boxProduct_hom_ext fun {n m} x y => by
    obtain rfl | ⟨v, a, rfl⟩ := suspension_cases x
    · rw [boxPairing_base_left]
      exact (toSuspension e he' ≫ fromSuspension e he).f_base _
    obtain rfl | ⟨w, b, rfl⟩ := suspension_cases y
    · rw [boxPairing_base_right]
      exact (toSuspension e he' ≫ fromSuspension e he).f_base _
    refine (congrArg ((fromSuspension e he).f _) (toSuspension_boxPairing e he' v w a b)).trans
      (Eq.trans ?_ (boxPairing_point v w a b).symm)
    exact congrArg (fun p : A × B => ((suspension A).boxProductSpectrum (suspension B)).act
      (realSum 0 0) (realSum n m) ((suspension A).boxPairing (suspension B) (unitPoint p.1)
        (unitPoint p.2)) (fromZero _ _ (OnePoint.sphereMul v w))) (e.apply_symm_apply (a, b))
  inv_hom_id := hom_ext fun V x => by
    obtain rfl | ⟨v, c, rfl⟩ := suspension_cases x
    · exact (fromSuspension e he ≫ toSuspension e he').f_base _
    have h := (toSuspension e he').f_act (realSum 0 0) V ((suspension A).boxPairing (suspension B)
      (unitPoint (e c).1) (unitPoint (e c).2)) (fromZero _ _ v)
    rw [toSuspension_boxPairing, Prod.mk.eta, e.symm_apply_apply] at h
    exact h.trans (congrArg (Quot.mk _) (Prod.ext (sphereAct_fromZero (realSum 0 0) v) rfl))

end Product

section Discrete

variable [DiscreteTopology A] [DiscreteTopology B]

omit [DiscreteTopology B] in
theorem isGeneratedBy_discrete : IsGeneratedBy KTest.{0} A :=
  (KTop.isGeneratedBy_iff A).2 inferInstance

variable (A B) in
/-- For discrete spaces `A` and `B`, the box product of the suspension spectra of `A` and `B` is the
suspension spectrum of `A × B`. -/
def discreteIso : (suspension A).boxProductSpectrum (suspension B) ≅ suspension (A × B) :=
  have := isGeneratedBy_discrete (A := A)
  have := isGeneratedBy_discrete (A := B)
  have := isGeneratedBy_discrete (A := A × B)
  have : WeakHausdorffSpace.{0} (A × B) := ⟨fun _ _ => isClosed_discrete _⟩
  suspensionIso (Equiv.refl (A × B)) continuous_id continuous_id.continuousGeneratedBy

theorem discreteIso_boxPairing {n m : ℕ} (v : OnePoint (real n).carrier)
    (w : OnePoint (real m).carrier) (a : A) (b : B) :
    (discreteIso A B).hom.f (realSum n m)
      ((suspension A).boxPairing (suspension B) (point v a) (point w b)) =
        point (OnePoint.sphereMul v w) (a, b) :=
  have := isGeneratedBy_discrete (A := A)
  have := isGeneratedBy_discrete (A := B)
  have := isGeneratedBy_discrete (A := A × B)
  have : WeakHausdorffSpace.{0} (A × B) := ⟨fun _ _ => isClosed_discrete _⟩
  toSuspension_boxPairing (Equiv.refl (A × B)) continuous_id.continuousGeneratedBy v w a b

end Discrete

end ComplementaryLemmas.BoxProduct
