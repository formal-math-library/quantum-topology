import Canon.CobordismSingularities.Proofs.Excision.ConfigPush
import Canon.CobordismSingularities.Proofs.Excision.LinkVectors
import Canon.CobordismSingularities.Proofs.Excision.PartsKan
import Canon.CobordismSingularities.Proofs.Excision.SingleBand
import Canon.CobordismSingularities.Proofs.Excision.Squeeze
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EdgeParam
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.DeformationCriterion

/-!
# Squeezing collar parts into the band

Moving the top radial coordinate keeps collar parts: the collar factor moves along.  So for a
class of configurations kept by squeezes, the members whose strata of codimension at most `k`
have top radial below one include by a levelwise weak equivalence.

## Main definitions

* `CobordismSingularities.Excision.narrowSet X`: the points within the band or on the top stratum.
* `CobordismSingularities.Excision.narrowPart X S`: the members of a class with these points only.

## Main results

* `CobordismSingularities.Excision.productSet_pushEntry`, `IsProductPart.pushField`.
* `CobordismSingularities.Excision.isWeakEquivalence_narrowPart`: the inclusion.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k : ℕ} {X : SingularityShape n (k + 1)}

/-- Stretching the top radial component, as a linear map. -/
def pushLinear (n : ℕ) (c : ℝ) : Ambient n →ₗ[ℝ] Ambient n where
  toFun := pushVector c
  map_add' e e' := Prod.ext (funext fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [pushVector, mul_add]
    · simp [pushVector, hj]) rfl
  map_smul' r e := Prod.ext (funext fun j ↦ by
    by_cases hj : j = 0
    · subst hj; simp [pushVector, mul_left_comm]
    · simp [pushVector, hj]) rfl

/-- A stretched frame of a collar is one. -/
theorem IsCollarFrame.push {f : Fin n → Ambient n} (hf : IsCollarFrame k f) (c : ℝ) :
    IsCollarFrame k fun q ↦ pushVector c (f q) := fun q ↦ by
  refine ⟨fun p hp ↦ ?_, fun h ↦ ?_⟩
  · have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ Set.mem_insert 0 _)
    simp [pushVector, hp0, (hf q).1 p hp]
  · show pushVector c (f q) = 0
    rw [(hf q).2 h]
    exact (pushLinear n c).map_zero

/-- The vectors of a product with stretched frame are the stretched vectors. -/
theorem isLinkVector_push_iff {x : X.Label (Fin.last k).succ} {j : Fin (k + 1)}
    {xE : HigherBord.TotalInf n 0} {f : Fin n → Ambient n} {d : Fin (n - (j : ℕ))} {c : ℝ}
    {e : Ambient n} : IsLinkVector x j xE (fun q ↦ pushVector c (f q)) d e ↔
      ∃ e₀, IsLinkVector x j xE f d e₀ ∧ pushVector c e₀ = e := by
  have hlink : ∀ v : ℕ → ℝ, pushVector c ((linkEmb (k + 1) k v, (0 : Fin n → ℝ)) : Ambient n) =
      (linkEmb (k + 1) k v, 0) := fun v ↦ by
    have h₀ := linkEmb_apply_of_mem_collarCoords v (Set.mem_insert (0 : ℕ) _ : 0 ∈ collarCoords k)
    refine Prod.ext (funext fun p ↦ ?_) rfl
    by_cases hp : p = 0
    · subst hp; simp [pushVector, h₀]
    · simp [pushVector, hp]
  have key : ∀ (v : ℕ → ℝ) (b : ℝ) (w : EuclideanSpace ℝ (Fin (n - (k + 1)))),
      pushVector c ((linkEmb (k + 1) k v, (0 : Fin n → ℝ)) +
          ((if h : n - (k + 1) < n then b • f ⟨n - (k + 1), h⟩ else 0) +
            ∑ q, w q • f (q.castLE (Nat.sub_le _ _)))) =
        (linkEmb (k + 1) k v, (0 : Fin n → ℝ)) +
          ((if h : n - (k + 1) < n then b • pushVector c (f ⟨n - (k + 1), h⟩) else 0) +
            ∑ q, w q • pushVector c (f (q.castLE (Nat.sub_le _ _)))) := fun v b w ↦ by
    show pushLinear n c _ = _
    rw [map_add, map_add, map_sum]
    refine congrArg₂ (· + ·) (hlink v) (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun q _ ↦ ?_))
    · split_ifs
      · exact (pushLinear n c).map_smul _ _
      · exact (pushLinear n c).map_zero
    · exact (pushLinear n c).map_smul _ _
  constructor
  · rintro ⟨zE, hE, hx, hsnd, b, w, hdir, rfl⟩
    exact ⟨_, ⟨zE, hE, hx, hsnd, b, w, hdir, rfl⟩, key _ b w⟩
  · rintro ⟨_, ⟨zE, hE, hx, hsnd, b, w, hdir, rfl⟩, rfl⟩
    exact ⟨zE, hE, hx, hsnd, b, w, hdir, key _ b w⟩

variable {l : ℕ} (h : RadialMove (Canon.TopologicalSimplex l))

/-- A point of a collar factor with frame, moved. -/
def pushFactor (w : Point n l × (Fin n → Ambient n)) : Point n l × (Fin n → Ambient n) :=
  (((Function.update w.1.1.1 0 (h.toFun w.1.2 (w.1.1.1 0)), w.1.1.2), w.1.2),
    fun q ↦ pushVector (h.speed w.1.2 (w.1.1.1 0)) (w.2 q))

/-- A moved point of a product is the point of the product of the moved factor. -/
theorem update_linkEmb_add (v y : ℕ → ℝ) (r : ℝ) :
    Function.update (linkEmb (k + 1) k v + y) 0 r =
      linkEmb (k + 1) k v + Function.update y 0 r := by
  have h₀ := linkEmb_apply_of_mem_collarCoords v (Set.mem_insert (0 : ℕ) _ : 0 ∈ collarCoords k)
  funext p
  by_cases hp : p = 0
  · subst hp; simp [h₀]
  · simp [hp]

/-- **Moves of the top radial keep products.** -/
theorem productSet_pushEntry (x : X.Label (Fin.last k).succ)
    (W : Set (Point n l × (Fin n → Ambient n))) :
    productSet x (pushFactor h '' W) = pushEntry h '' productSet x W := by
  have h₀ : ∀ v : ℕ → ℝ, linkEmb (k + 1) k v 0 = 0 := fun v ↦
    linkEmb_apply_of_mem_collarCoords v (Set.mem_insert (0 : ℕ) _)
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, j, zE, hE, h₁, h₂, h₃⟩
    choose e he he' using fun d : Fin (n - (j : ℕ)) ↦ isLinkVector_push_iff.1
      (show IsLinkVector x j zE.1.1 (pushFactor h w).2 d (z.2.2 (d.castLE (Nat.sub_le _ _))) from
        (dif_pos d.isLt).mp (h₃ (d.castLE (Nat.sub_le _ _))))
    refine ⟨((((linkEmb (k + 1) k zE.1.1.1 + w.1.1.1, w.1.1.2), w.1.2) : Point n l),
      ((z.2.1, fun d ↦ if hd : (d : ℕ) < n - (j : ℕ) then e ⟨d, hd⟩ else 0) : ConfigValue X)),
      ⟨w, hw, j, zE, hE, rfl, h₂, fun d ↦ ?_⟩, ?_⟩
    · by_cases hd : (d : ℕ) < n - (j : ℕ) <;> simp [hd, he]
    refine Prod.ext ?_ (Prod.ext rfl (funext fun d ↦ ?_))
    · rw [h₁]
      simp [pushEntry, pushFactor, update_linkEmb_add, h₀]
    · show pushVector (h.speed w.1.2 ((linkEmb (k + 1) k zE.1.1.1 + w.1.1.1) 0)) _ = z.2.2 d
      rw [show (linkEmb (k + 1) k zE.1.1.1 + w.1.1.1) 0 = w.1.1.1 0 by simp [h₀]]
      by_cases hd : (d : ℕ) < n - (j : ℕ)
      · simpa [hd] using he' ⟨d, hd⟩
      · rw [(dif_neg hd).mp (h₃ d)]
        simp only [dif_neg hd]
        exact (pushLinear n _).map_zero
  · rintro ⟨⟨p, v⟩, ⟨w, hw, j, zE, hE, h₁, h₂, h₃⟩, rfl⟩
    obtain rfl : p = ((linkEmb (k + 1) k zE.1.1.1 + w.1.1.1, w.1.1.2), w.1.2) := h₁
    refine ⟨_, mem_image_of_mem _ hw, j, zE, hE, ?_, h₂, fun d ↦ ?_⟩
    · simp [pushEntry, pushFactor, update_linkEmb_add, h₀]
    · have hr : (linkEmb (k + 1) k zE.1.1.1 + w.1.1.1) 0 = w.1.1.1 0 := by simp [h₀]
      simp only [pushEntry, pushValue, hr]
      by_cases hd : (d : ℕ) < n - (j : ℕ)
      · rw [dif_pos hd]
        exact isLinkVector_push_iff.2 ⟨_, (dif_pos hd).mp (h₃ d), rfl⟩
      · rw [dif_neg hd, (dif_neg hd).mp (h₃ d)]
        exact (pushLinear n _).map_zero

variable {m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (configType X)) m K a}

/-- Moves of the top radial keep collar parts. -/
theorem IsProductPart.pushField {x : X.Label (Fin.last k).succ} {β : Fin m}
    (hσ : IsProductPart x σ β) (h : RadialMove (Canon.TopologicalSimplex a.len)) :
    IsProductPart x (pushField σ h) β := by
  obtain ⟨hlabel, W, hW, hmem⟩ := hσ
  refine ⟨fun z hz hk ↦ ?_, pushFactor h '' W, ?_, fun z hz ↦ ?_⟩
  · rw [strata_pushField] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    exact hlabel z₀ hz₀ hk
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun p hp ↦ ?_, (hW w hw).2.push _⟩
    have hp0 : p ≠ 0 := fun h ↦ hp (h ▸ Set.mem_insert 0 _)
    simp [pushFactor, hp0, (hW w hw).1 p hp]
  · rw [strata_pushField, productSet_pushEntry]
    constructor
    · rintro ⟨z₀, hz₀, rfl⟩
      exact ⟨z₀, (hmem z₀ hz).1 hz₀, rfl⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      exact ⟨z₀, (hmem z₀ hz).2 hz₀, rfl⟩

/-- Moves of the top radial keep the codimensions present. -/
theorem forall_codim_le_pushField (hσ : ∀ p : σ.family.total, codim (value σ p) ≤ k)
    (h : RadialMove (Canon.TopologicalSimplex a.len)) :
    ∀ p : (pushField σ h).family.total, codim (value (pushField σ h) p) ≤ k := fun ⟨p, hp⟩ ↦ by
  obtain ⟨q, hq, rfl⟩ := (total_pushField σ h).subset hp
  rw [value_pushField σ h ⟨q, hq⟩ hp]
  exact hσ ⟨q, hq⟩

variable (X)

/-- The points within the band or on the top stratum. -/
def narrowSet : Set (Canon.Bordism.Ambient n × (configType X).Value) :=
  (Set.ofPred fun z ↦ k < codim z.2) ∪ Set.ofPred fun z ↦ |coordPart n z.1.1 0| < 1

/-- The points within the band or on the top stratum form an open set. -/
theorem isOpen_narrowSet : IsOpen (narrowSet X) :=
  ((isOpen_discrete (Set.ofPred fun L : WithDiscreteTopology (Σ j, X.Label j) ↦
      k < (L.ofTopology.1 : ℕ))).preimage (continuous_fst.comp continuous_snd)).union
    (isOpen_lt (continuous_abs.comp ((continuous_apply _).comp
      (continuous_fst.comp continuous_fst))) continuous_const)

/-- The members of a class with points within the band or on the top stratum only. -/
def narrowPart (S : Local.Sub (fieldBord (configType X))) :
    Local.Sub (fieldBord (configType X)) :=
  valueSetSub (D := configType X) (narrowSet X) (isOpen_narrowSet X) S

/-- Such members lie in the class. -/
theorem narrowPart_le (S : Local.Sub (fieldBord (configType X))) : narrowPart X S ≤ S :=
  Local.Sub.inter_le_right _ _

/-- Such members form a class for excision in a banded class kept by restrictions. -/
theorem isExcisionClass_narrowPart {S : Local.Sub (fieldBord (configType X))}
    (hb : IsBandedClass S) (hr : IsRestrictionClosed S) : IsExcisionClass (narrowPart X S) :=
  have h : IsMemberwise (CobordismLow.Tower.pointSub (D := configType X)
      (isPointProperty_valuePoint (D := configType X) (isOpen_narrowSet X))) :=
    .of_forall (fun e v ↦ (e, v) ∈ narrowSet X) fun _ ↦ Iff.rfl
  .of_banded (h.isBandedClass.inter hb) (IsRestrictionClosed.inter h.isRestrictionClosed hr)

/-- Squeezes commute with the maps of parameters. -/
theorem pushField_squeeze_map {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (σ : ((fieldBord (configType X)).obj d).obj L) (t : (Δ[1] : SSet.{0}).obj L) {M : ℝ}
    (hM : 0 < M) :
    (pushField (((fieldBord (configType X)).obj d).map f σ :
        StructuredFamily (fieldStructure (configType X)) _ _ _)
      (squeezeMove (edgeParam ((Δ[1] : SSet.{0}).map f t)) hM) :
      ((fieldBord (configType X)).obj d).obj L') =
    ((fieldBord (configType X)).obj d).map f
      (pushField (σ : StructuredFamily (fieldStructure (configType X)) _ _ _)
        (squeezeMove (edgeParam t) hM)) := by
  have e : ∀ σ : ((fieldBord (configType X)).obj d).obj L,
      ((fieldBord (configType X)).obj d).map f σ = DimensionOne.pullField
        (a := L'.unop) (b := L.unop) (Canon.TopologicalSimplex.map f.unop) σ :=
    fun σ ↦ ((Stage.fieldPullbacks (configType X)).pull_map f.unop σ).symm
  rw [e σ, edgeParam_map]
  refine Eq.trans ?_ (e _).symm
  exact (pullField_pushField (σ : StructuredFamily (fieldStructure (configType X)) _ _ _)
    (squeezeMove (edgeParam t) hM) (Canon.TopologicalSimplex.map f.unop)).symm

/-- **Squeezing.** In a banded class of configurations kept by restrictions and by squeezes the
members with points within the band or on the top stratum only include by a weak equivalence. -/
theorem isWeakEquivalence_narrowPart {S : Local.Sub (fieldBord (configType X))}
    (hb : IsBandedClass S) (hr : IsRestrictionClosed S)
    (hpush : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (σ : ((fieldBord (configType X)).obj d).obj L)
      (h : RadialMove (Canon.TopologicalSimplex L.unop.len)), S.Mem σ →
        S.Mem (pushField (σ : StructuredFamily (fieldStructure (configType X)) _ _ _) h :
          ((fieldBord (configType X)).obj d).obj L))
    (d : Local.Index n) :
    Canon.IsWeakEquivalence ((Local.Sub.homOfLE (narrowPart_le X S)).app d) := by
  let A : (((fieldBord (configType X)).obj d : SSet.{0})).Subcomplex := (narrowPart X S).set d
  let B : (((fieldBord (configType X)).obj d : SSet.{0})).Subcomplex := S.set d
  have : SSet.KanComplex (A : SSet.{0}) := (isExcisionClass_narrowPart X hb hr).kanComplex d
  have : SSet.KanComplex (B : SSet.{0}) := (IsExcisionClass.of_banded hb hr).kanComplex d
  refine Canon.isWeakEquivalence_homOfLe_of_deformations (A := A) (B := B)
    (fun _ σ hσ ↦ narrowPart_le X S σ hσ) fun l t ↦ ?_
  let t' : StructuredFamily (fieldStructure (configType X)) _ _ ⦋l⦌ := t.1
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (Bornology.forall_isBounded_image_eval_iff.2 t'.family.isBordismFamily_total.bounded (n + 2))
  have hM : (0 : ℝ) < |C| + 1 := by positivity
  let D : (B : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    { app := fun L ↦ ↾fun w ↦ ⟨pushField
          (w.1.1 : StructuredFamily (fieldStructure (configType X)) _ _ _)
          (squeezeMove (edgeParam w.2) hM), hpush w.1.1 _ w.1.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        Subtype.ext (pushField_squeeze_map X f w.1.1 w.2 hM) }
  refine ⟨D, ?_, fun L z hz ↦ ⟨fun p ↦ ?_, hpush z.1.1 _ z.1.2⟩, fun p ↦ ?_,
    hpush t.1 _ t.2⟩
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    refine pushField_eq_self _ _ fun q ↦ ?_
    have h0 := edgeParam_ι₀ z q.2
    exact (congrArg (fun c : ℝ ↦ -(c * squeezeShift (|C| + 1) q.1)) h0).trans (by simp)
  · let z' : StructuredFamily (fieldStructure (configType X)) _ _ _ := z.1.1
    obtain ⟨p', hp'⟩ := p
    obtain ⟨q, hq, rfl⟩ := (total_pushField z' (squeezeMove (edgeParam z.2) hM)).subset hp'
    show _ ∨ |coordPart n (pushPoint (squeezeMove (edgeParam z.2) hM) q).1.1 0| < 1
    rcases hz.1 ⟨q, hq⟩ with h | h
    · exact Or.inl (h.trans_eq ((congrArg codim
        (value_pushField z' (squeezeMove (edgeParam z.2) hM) ⟨q, hq⟩ hp')).symm))
    · refine Or.inr (lt_of_le_of_lt ?_ h)
      simpa [coordPart, pushPoint] using abs_squeezeMove_le hM q.2 (q.1.1 (n + 2))
  · obtain ⟨p', hp'⟩ := p
    obtain ⟨q, hq, rfl⟩ := (total_pushField t' _).subset hp'
    refine Or.inr ?_
    show |coordPart n (pushPoint _ q).1.1 0| < 1
    have hb : |q.1.1 (n + 2)| ≤ |C| + 1 :=
      ((hC _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩).trans (le_abs_self C)).trans (by linarith)
    simp only [coordPart, pushPoint, Nat.add_zero, Function.update_self]
    exact abs_squeezeMove_lt_one hM q.2 (edgeParam_ι₁ t q.2) hb

end CobordismSingularities.Excision

end
