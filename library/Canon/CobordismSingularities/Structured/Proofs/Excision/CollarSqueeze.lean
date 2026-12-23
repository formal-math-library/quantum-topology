import Canon.CobordismSingularities.Proofs.Excision.CollarSqueeze
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarLift
import Canon.CobordismSingularities.Structured.Proofs.Excision.Glued
import Canon.CobordismSingularities.Structured.Proofs.Excision.PushCollared

/-!
# Squeezing collar families into the band

Moving the top radial coordinate keeps collar families: the recorded representatives move along,
with their vectors stretched by the speed.  So for a class of families with recorded classes
which is kept by moves, the members whose points of codimension at most `k` have top radial less
than one include by a levelwise weak equivalence.

## Main definitions

* `CobordismSingularities.Structured.Excision.pushCollar σ h`: the moved family.
* `CobordismSingularities.Structured.Excision.narrowPart X S`: the members of a class with points
  within the band or on the deepest stratum only.

## Main results

* `CobordismSingularities.Structured.Excision.IsCollarFamily.pushCollar`: collar families are
  kept.
* `CobordismSingularities.Structured.Excision.isWeakEquivalence_narrowPart`: the inclusion.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value fieldBord_map_apply)
open CobordismLow.DimensionOne (pullField pullPoint)
open CobordismSingularities.Excision (coordPart RadialMove pushPoint squeezeMove squeezeShift
  abs_squeezeMove_le abs_squeezeMove_lt_one valueSetSub isPointProperty_valuePoint IsMemberwise
  IsRestrictionClosed)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}

section Push

variable (σ : StructuredFamily (fieldStructure (collarType X)) m K a)
  (h : RadialMove (Canon.TopologicalSimplex a.len))

/-- A family with recorded classes with the top radial moved and the vectors stretched. -/
def pushCollar : StructuredFamily (fieldStructure (collarType X)) m K a :=
  ⟨(pushField (forgetCollar σ) h).family, ({
    value := fun p ↦
      let q := (fits_move (forgetCollar σ) h).oldPoint p
      (value (pushField (forgetCollar σ) h) p,
        ⟨(value σ q).2.get.map (pushStratum (h.speed q.1.2 (q.1.1.1 (n + 2))))⟩)
    continuous_value :=
      ((pushField (forgetCollar σ) h).str : TangentField (configType X)
        (pushField (forgetCollar σ) h).family.total).continuous_value.prodMk continuous_top
    isAdmissible := fun _ ↦ ⟨trivial, trivial⟩ } :
    TangentField (collarType X) (pushField (forgetCollar σ) h).family.total)⟩

/-- The parts are the moved parts. -/
theorem part_pushCollar (β : Fin m) :
    (pushCollar σ h).family.part β = pushPoint h '' σ.family.part β :=
  part_pushField (forgetCollar σ) h β

/-- The points are the moved points. -/
theorem total_pushCollar : (pushCollar σ h).family.total = pushPoint h '' σ.family.total :=
  total_pushField (forgetCollar σ) h

/-- The value at a moved point. -/
theorem value_pushCollar (p : σ.family.total)
    (hp : pushPoint h p.1 ∈ (pushCollar σ h).family.total) :
    value (pushCollar σ h) ⟨pushPoint h p.1, hp⟩ =
      (pushValue (h.speed p.1.2 (p.1.1.1 (n + 2))) (value σ p).1,
        ⟨(value σ p).2.get.map (pushStratum (h.speed p.1.2 (p.1.1.1 (n + 2))))⟩) := by
  have hq : (fits_move (forgetCollar σ) h).oldPoint ⟨pushPoint h p.1, hp⟩ = p :=
    Subtype.ext ((h.move (pushCoord (forgetCollar σ))).homeo.symm_apply_eq.2
      (apply_move_pushCoord (forgetCollar σ) h p.1).symm)
  exact Prod.ext (value_pushField (forgetCollar σ) h p hp) (congrArg (fun q : σ.family.total ↦
    (⟨(value σ q).2.get.map (pushStratum (h.speed q.1.2 (q.1.1.1 (n + 2))))⟩ : TopDatum X)) hq)

/-- Moves commute with maps of parameters. -/
theorem pullField_pushCollar
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    pullField u (pushCollar σ h) = pushCollar (pullField u σ) (h.pull u) := by
  refine StructuredFamily.eq_of_value_eq
    (congrArg Sigma.fst (pullField_pushField (forgetCollar σ) h u) :) fun p hp hp' ↦ ?_
  obtain ⟨q, hq, rfl⟩ := (total_pushCollar (pullField u σ) (h.pull u)).subset hp'
  have e := value_pushCollar (pullField u σ) (h.pull u) ⟨q, hq⟩ hp'
  have e' := value_pushCollar σ h (pullPoint u σ.1 ⟨q, hq⟩)
    (pullPoint u (pushCollar σ h).1 ⟨_, hp⟩).2
  exact e'.trans e.symm

/-- A move of the line without shift does nothing. -/
theorem pushCollar_eq_self (h₀ : ∀ q, h.shift q = 0) : pushCollar σ h = σ := by
  refine StructuredFamily.eq_of_value_eq
    (congrArg Sigma.fst (pushField_eq_self (forgetCollar σ) h h₀) :) fun p hp hp' ↦ ?_
  have hfix : pushPoint h p = p := by simp [pushPoint, RadialMove.toFun, h₀]
  have hp'' : pushPoint h p ∈ (pushCollar σ h).family.total := hfix.symm ▸ hp
  have e := value_pushCollar σ h ⟨p, hp'⟩ hp''
  have hs : h.speed p.2 (p.1.1 (n + 2)) = 1 :=
    h.speed_eq_one_of_fixed _ (δ := |p.1.1 (n + 2)| + 1) (fun r _ ↦ h₀ _) (lt_add_one _)
  refine ((congrArg (value (pushCollar σ h)) (Subtype.ext hfix.symm :
    (⟨p, hp⟩ : (pushCollar σ h).family.total) = ⟨_, hp''⟩)).trans e).trans ?_
  simp only [hs]
  refine Prod.ext (pushValue_one _) ?_
  show (⟨Option.map _ _⟩ : TopDatum X) = ⟨_⟩
  rw [show (pushStratum 1 : StratumValue X (Fin.last k).succ → _) = id from
    funext pushStratum_one, Option.map_id]
  rfl

variable {σ h}

/-- **Moves of the top radial keep collar families.** -/
theorem IsCollarFamily.pushCollar (hσ : IsCollarFamily σ)
    (h : RadialMove (Canon.TopologicalSimplex a.len)) :
    IsCollarFamily (pushCollar σ h) := by
  refine IsCollared.push hσ h subset_rfl (part_pushCollar σ h) (fun p hp ↦ ?_)
    (fun _ _ _ _ ↦ mem_univ _) (fun _ _ _ _ ↦ mem_univ _) Filter.univ_mem (fun p hp _ ↦ ?_)
    fun _ _ hn ↦ absurd (mem_univ _) hn
  · exact value_pushField (forgetCollar σ) h p hp
  · exact congrArg (fun v : (collarType X).Value ↦ v.2.get) (value_pushCollar σ h p hp)

/-- Moves keep the codimensions present. -/
theorem codim_le_pushField {τ : StructuredFamily (fieldStructure (configType X)) m K a}
    (hτ : ∀ p : τ.family.total, codim (value τ p) ≤ k)
    (h : RadialMove (Canon.TopologicalSimplex a.len)) :
    ∀ p : (Excision.pushField τ h).family.total, codim (value (Excision.pushField τ h) p) ≤ k :=
  fun ⟨p, hp⟩ ↦ by
    obtain ⟨q, hq, rfl⟩ := (total_pushField τ h).subset hp
    rw [value_pushField τ h ⟨q, hq⟩ hp]
    exact hτ ⟨q, hq⟩

end Push

variable (X)

/-- The members of a class with points within the band or on the deepest stratum only. -/
def narrowPart (S : Local.Sub (fieldBord (collarType X))) :
    Local.Sub (fieldBord (collarType X)) :=
  valueSetSub (D := collarType X) (narrowSet X) (isOpen_narrowSet X) S

/-- Such members lie in the class. -/
theorem narrowPart_le (S : Local.Sub (fieldBord (collarType X))) : narrowPart X S ≤ S :=
  Local.Sub.inter_le_right _ _

/-- Such members form a class for excision in a glued class kept by restrictions. -/
theorem isExcisionClass_narrowPart {S : Local.Sub (fieldBord (collarType X))}
    (hg : IsGlued S) (hr : IsRestrictionClosed S) :
    CobordismSingularities.Excision.IsExcisionClass (narrowPart X S) :=
  have h : IsMemberwise (CobordismLow.Tower.pointSub (D := collarType X)
      (isPointProperty_valuePoint (D := collarType X) (isOpen_narrowSet X))) :=
    .of_forall (fun e v ↦ (e, v) ∈ narrowSet X) fun _ ↦ Iff.rfl
  IsExcisionClass.of_glued (IsGlued.inter (IsBandedClass.isGlued h.isBandedClass) hg)
    (IsRestrictionClosed.inter h.isRestrictionClosed hr)

/-- Squeezes commute with the maps of parameters. -/
theorem pushCollar_squeeze_map {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (σ : ((fieldBord (collarType X)).obj d).obj L) (t : (Δ[1] : SSet.{0}).obj L) {M : ℝ}
    (hM : 0 < M) :
    (pushCollar (((fieldBord (collarType X)).obj d).map f σ :
        StructuredFamily (fieldStructure (collarType X)) _ _ _)
      (squeezeMove (edgeParam ((Δ[1] : SSet.{0}).map f t)) hM) :
      ((fieldBord (collarType X)).obj d).obj L') =
    ((fieldBord (collarType X)).obj d).map f
      (pushCollar (σ : StructuredFamily (fieldStructure (collarType X)) _ _ _)
        (squeezeMove (edgeParam t) hM)) := by
  have e : ∀ σ : ((fieldBord (collarType X)).obj d).obj L,
      ((fieldBord (collarType X)).obj d).map f σ = DimensionOne.pullField
        (a := L'.unop) (b := L.unop) (Canon.TopologicalSimplex.map f.unop) σ :=
    fun σ ↦ ((Stage.fieldPullbacks (collarType X)).pull_map f.unop σ).symm
  rw [e σ, edgeParam_map]
  refine Eq.trans ?_ (e _).symm
  exact (pullField_pushCollar (σ : StructuredFamily (fieldStructure (collarType X)) _ _ _)
    (squeezeMove (edgeParam t) hM) (Canon.TopologicalSimplex.map f.unop)).symm

/-- **Squeezing.** In a glued class of families with recorded classes, kept by restrictions and by
moves of the top radial, the members with points within the band or on the deepest stratum only
include by a weak equivalence. -/
theorem isWeakEquivalence_narrowPart {S : Local.Sub (fieldBord (collarType X))}
    (hg : IsGlued S) (hr : IsRestrictionClosed S)
    (hpush : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
      (σ : ((fieldBord (collarType X)).obj d).obj L)
      (h : RadialMove (Canon.TopologicalSimplex L.unop.len)), S.Mem σ →
        S.Mem (pushCollar (σ : StructuredFamily (fieldStructure (collarType X)) _ _ _) h :
          ((fieldBord (collarType X)).obj d).obj L))
    (d : Local.Index n) :
    Canon.IsWeakEquivalence ((Local.Sub.homOfLE (narrowPart_le X S)).app d) := by
  let A : (((fieldBord (collarType X)).obj d : SSet.{0})).Subcomplex := (narrowPart X S).set d
  let B : (((fieldBord (collarType X)).obj d : SSet.{0})).Subcomplex := S.set d
  have : SSet.KanComplex (A : SSet.{0}) := (isExcisionClass_narrowPart X hg hr).kanComplex d
  have : SSet.KanComplex (B : SSet.{0}) := (IsExcisionClass.of_glued hg hr).kanComplex d
  refine Canon.isWeakEquivalence_homOfLe_of_deformations (A := A) (B := B)
    (fun _ σ hσ ↦ narrowPart_le X S σ hσ) fun l t ↦ ?_
  let t' : StructuredFamily (fieldStructure (collarType X)) _ _ ⦋l⦌ := t.1
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (Bornology.forall_isBounded_image_eval_iff.2 t'.family.isBordismFamily_total.bounded (n + 2))
  have hM : (0 : ℝ) < |C| + 1 := by positivity
  let D : (B : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    { app := fun L ↦ ↾fun w ↦ ⟨pushCollar
          (w.1.1 : StructuredFamily (fieldStructure (collarType X)) _ _ _)
          (squeezeMove (edgeParam w.2) hM), hpush w.1.1 _ w.1.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun w ↦
        Subtype.ext (pushCollar_squeeze_map X f w.1.1 w.2 hM) }
  refine ⟨D, ?_, fun L z hz ↦ ⟨fun p ↦ ?_, hpush z.1.1 _ z.1.2⟩, fun p ↦ ?_,
    hpush t.1 _ t.2⟩
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    refine pushCollar_eq_self _ _ fun q ↦ ?_
    have h0 := edgeParam_ι₀ z q.2
    exact (congrArg (fun c : ℝ ↦ -(c * squeezeShift (|C| + 1) q.1)) h0).trans (by simp)
  · let z' : StructuredFamily (fieldStructure (collarType X)) _ _ _ := z.1.1
    obtain ⟨p', hp'⟩ := p
    obtain ⟨q, hq, rfl⟩ := (total_pushCollar z' (squeezeMove (edgeParam z.2) hM)).subset hp'
    show _ ∨ |coordPart n (pushPoint (squeezeMove (edgeParam z.2) hM) q).1.1 0| < 1
    rcases hz.1 ⟨q, hq⟩ with h | h
    · exact Or.inl (h.trans_eq ((congrArg (fun v : (collarType X).Value ↦ codim v.1)
        (value_pushCollar z' (squeezeMove (edgeParam z.2) hM) ⟨q, hq⟩ hp')).symm))
    · refine Or.inr (lt_of_le_of_lt ?_ h)
      simpa [coordPart, pushPoint] using abs_squeezeMove_le hM q.2 (q.1.1 (n + 2))
  · obtain ⟨p', hp'⟩ := p
    obtain ⟨q, hq, rfl⟩ := (total_pushCollar t' _).subset hp'
    refine Or.inr ?_
    show |coordPart n (pushPoint _ q).1.1 0| < 1
    have hb : |q.1.1 (n + 2)| ≤ |C| + 1 :=
      ((hC _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩).trans (le_abs_self C)).trans (by linarith)
    simp only [coordPart, pushPoint, Nat.add_zero, Function.update_self]
    exact abs_squeezeMove_lt_one hM q.2 (edgeParam_ι₁ t q.2) hb

end CobordismSingularities.Structured.Excision
