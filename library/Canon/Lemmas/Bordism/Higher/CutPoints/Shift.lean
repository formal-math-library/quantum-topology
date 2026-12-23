import Canon.Lemmas.Bordism.Higher.StrShift
import Canon.Lemmas.CobordismProgram.StructuredFamily

/-!
# Structured families with a coordinate put in front

A structured family in `ℝ^∞ × ℝ^k` stays one when a coordinate with a constant value is put in
front of the coordinates of `ℝ^∞`.

## Main results

* `CobordismProgram.IsFamily.shift`: the family in one more coordinate.
* `CobordismProgram.IsStructuredFamily.shift`: the structured family.
-/

open Bundle HigherBord

noncomputable section

namespace CobordismProgram

variable {r k l d : ℕ} {M : Set (Total r k l)} {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}

namespace IsFamily

/-- A family with a coordinate of constant value `a` put in front is a family. -/
theorem shift (h : IsFamily d Ω M) (a : ℝ) :
    IsFamily d Ω {x : Total (r + 1) k l | x.tail ∈ M ∧ x.1 0 = a} where
  mem_domain x hx := h.mem_domain _ hx.1
  isCompact_inter K hK hKc := by
    let ι : Total r k l → Total (r + 1) k l := fun y => (Fin.cons a y.1, y.2)
    have hι : Continuous ι :=
      (Continuous.finCons (A := fun _ => ℝ) continuous_const continuous_fst).prodMk continuous_snd
    have he : {x : Total (r + 1) k l | x.tail ∈ M ∧ x.1 0 = a} ∩ Prod.snd ⁻¹' K =
        ι '' (M ∩ Prod.snd ⁻¹' K) := by
      ext x
      constructor
      · rintro ⟨⟨hx, hx0⟩, hxK⟩
        refine ⟨x.tail, ⟨hx, hxK⟩, Prod.ext (funext fun i => ?_) rfl⟩
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [ι, hx0]
        · simp [ι, Total.tail]
      · rintro ⟨y, ⟨hy, hyK⟩, rfl⟩
        have : Total.tail (ι y) = y :=
          Prod.ext (funext fun i => by simp [ι, Total.tail]) rfl
        exact ⟨⟨this.symm ▸ hy, by simp [ι]⟩, hyK⟩
    rw [he]
    exact (h.isCompact_inter K hK hKc).image hι
  submersion _ hx := (h.submersion _ hx.1).tail a hx.2

/-- The vertical vectors of a family with a constant coordinate put in front. -/
theorem mem_verticalSpace_shift (h : IsFamily d Ω M) {a : ℝ} {x : Total (r + 1) k l}
    (hx : x.tail ∈ M ∧ x.1 0 = a) (v : (Fin (r + 1) → ℝ) × (Fin k → ℝ)) :
    v ∈ verticalSpace {x : Total (r + 1) k l | x.tail ∈ M ∧ x.1 0 = a} x ↔
      ((fun i => v.1 i.succ, v.2) : (Fin r → ℝ) × (Fin k → ℝ)) ∈
        verticalSpace M x.tail ∧ v.1 0 = 0 := by
  obtain ⟨-, c, F, -, hF, -⟩ := h.submersion _ hx.1
  have hxM : Ambient.tail r k l x.toAmbient ∈ Total.toAmbient '' M := ⟨x.tail, hx.1, rfl⟩
  have hx0 : Ambient.firstCoord r k l x.toAmbient = a := hx.2
  have hT := tangentSpace_preimage_inter_level (Ambient.tail r k l) (Ambient.firstCoord r k l) a
    (fun e => (Fin.cons 0 e.1, e.2))
    (fun e => Prod.ext (funext fun i => by simp [Ambient.tail]) rfl)
    (fun e => by simp [Ambient.firstCoord])
    (u := (Pi.single 0 1, 0))
    (Prod.ext (funext fun i => by simp [Ambient.tail, Fin.succ_ne_zero]) rfl)
    (by simp [Ambient.firstCoord]) hxM hx0 hF
  unfold verticalSpace
  rw [Total.image_tail_preimage a M, hT]
  simp only [Submodule.mem_comap, Submodule.mem_inf, LinearMap.mem_ker]
  rfl

end IsFamily

namespace IsStructuredFamily

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- A family with a bundle map is moved into one more coordinate, put in front with a constant
value. -/
theorem exists_shift {f : verticalBundle M → TotalSpace F E} (hM : IsFamily d Ω M)
    (hf : IsBundleMap F M f) (a : ℝ) :
    ∃ (M' : Set (Total (r + 1) k l)) (f' : verticalBundle M' → TotalSpace F E),
      IsFamily d Ω M' ∧ IsBundleMap F M' f' ∧
        bundleGraph f' = GraphInf.shift a '' bundleGraph f := by
  obtain ⟨hfc, hL⟩ := hf
  let φ : verticalBundle {x : Total (r + 1) k l | x.tail ∈ M ∧ x.1 0 = a} →
      verticalBundle M := fun q =>
    ⟨(q.1.1.tail, (fun i => q.1.2.1 i.succ, q.1.2.2)), q.2.1.1,
      ((hM.mem_verticalSpace_shift q.2.1 q.1.2).1 q.2.2).1⟩
  have hφ : Continuous φ := by
    apply Continuous.subtype_mk
    exact (Total.continuous_tail.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (((continuous_pi fun i : Fin r => (continuous_apply i.succ).comp continuous_fst).prodMk
        continuous_snd).comp (continuous_snd.comp continuous_subtype_val))
  refine ⟨_, f ∘ φ, hM.shift a, ⟨hfc.comp hφ, fun x => ?_⟩, ?_⟩
  · obtain ⟨b, L, hLb⟩ := hL ⟨x.1.tail, x.2.1⟩
    let T : verticalSpace {x : Total (r + 1) k l | x.tail ∈ M ∧ x.1 0 = a} x.1
        ≃ₗ[ℝ] verticalSpace M x.1.tail :=
      { toFun := fun v => ⟨(fun i => v.1.1 i.succ, v.1.2),
          ((hM.mem_verticalSpace_shift x.2 v.1).1 v.2).1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun w => ⟨(Fin.cons 0 w.1.1, w.1.2),
          (hM.mem_verticalSpace_shift x.2 _).2 ⟨by simp, by simp⟩⟩
        left_inv := fun v => Subtype.ext (Prod.ext (funext fun i => Fin.cases
          (by simpa using ((hM.mem_verticalSpace_shift x.2 v.1).1 v.2).2.symm)
          (fun i => by simp) i) rfl)
        right_inv := fun w => Subtype.ext (Prod.ext (funext fun i => by simp) rfl) }
    exact ⟨b, T.trans L, fun v => hLb (T v)⟩
  · ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨φ q, rfl⟩, Prod.ext (Prod.ext
        (Prod.ext (extendZero_eq_shiftInf _ q.2.1.2).symm rfl)
        (Prod.ext (extendZero_eq_shiftInf _
          ((hM.mem_verticalSpace_shift q.2.1 q.1.2).1 q.2.2).2).symm rfl)) rfl⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      have hd : Total.tail ((Fin.cons a q.1.1.1 : Fin (r + 1) → ℝ), q.1.1.2) = q.1.1 :=
        Prod.ext (funext fun i => by simp [Total.tail]) rfl
      have hxM : Total.tail ((Fin.cons a q.1.1.1 : Fin (r + 1) → ℝ), q.1.1.2) ∈ M ∧
          (Fin.cons a q.1.1.1 : Fin (r + 1) → ℝ) 0 = a := ⟨hd.symm ▸ q.2.1, by simp⟩
      have hvd : ((fun i => (Fin.cons 0 q.1.2.1 : Fin (r + 1) → ℝ) i.succ, q.1.2.2) :
          (Fin r → ℝ) × (Fin k → ℝ)) = q.1.2 := Prod.ext (funext fun i => by simp) rfl
      refine ⟨⟨(((Fin.cons a q.1.1.1 : Fin (r + 1) → ℝ), q.1.1.2),
        ((Fin.cons 0 q.1.2.1 : Fin (r + 1) → ℝ), q.1.2.2)), hxM,
          (hM.mem_verticalSpace_shift hxM _).2
            ⟨by rw [hvd, hd]; exact q.2.2, by simp⟩⟩, ?_⟩
      have hs : ∀ (b : ℝ) (v : Fin r → ℝ),
          extendZero (r + 1) (Fin.cons b v) = shiftInf b (extendZero r v) := fun b v => by
        rw [extendZero_eq_shiftInf _ (Fin.cons_zero _ _)]
        exact congrArg (fun v => shiftInf b (extendZero r v)) (funext fun i => by simp)
      refine Prod.ext (Prod.ext (Prod.ext (hs _ _) rfl) (Prod.ext (hs _ _) rfl)) ?_
      exact congrArg f (Subtype.ext (Prod.ext hd hvd))

/-- **A structured family stays one when a constant coordinate is put in front.** -/
theorem shift {G : Set (GraphInf F E k l)} (h : IsStructuredFamily F E d Ω G) (a : ℝ) :
    IsStructuredFamily F E d Ω (GraphInf.shift a '' G) := fun s => by
  obtain ⟨U, hU, hs, r, M, f, hM, hf, hG⟩ := h s
  obtain ⟨M', f', hM', hf', hG'⟩ := exists_shift hM hf a
  refine ⟨U, hU, hs, r + 1, M', f', hM', hf', ?_⟩
  rw [hG', hG]
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hwU⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, hwU⟩
  · rintro ⟨⟨w, hw, rfl⟩, hwU⟩
    exact ⟨w, ⟨hw, hwU⟩, rfl⟩

end IsStructuredFamily

end CobordismProgram
