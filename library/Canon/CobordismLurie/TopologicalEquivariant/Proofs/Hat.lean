import Canon.CobordismLurie.TopologicalEquivariant.Proofs.Counit
import Canon.CobordismLurie.TopologicalEquivariant.Proofs.ProductRealization
import Canon.Lemmas.CobordismLow.CW.DiscLift
import Canon.Lemmas.CobordismLow.Equivariant.SimplexLift
import Mathlib.Topology.LocalAtTarget

/-!
# The continuous extension of a simplicial equivariant map

For a principal bundle `π : P → X` and an action of the group on `Y`, a simplex of equivariant
maps from the singular simplices of `P` to those of `Y` gives on every singular simplex of `X` a
family of points of the associated bundle `(P × Y)/G`. These families fit together to a map on the
product of the realisation with the parameter simplex, and so to one equivariant map on the
pulled-back bundle.

## Main definitions

* `CobordismLurie.TopEq.Assoc`: the associated bundle.

## Main results

* `CobordismLurie.TopEq.exists_divide`: the coordinate of a point of the associated bundle in a
  frame over the same point is continuous.
* `CobordismLurie.TopEq.exists_isHat`: the extension.
* `CobordismLurie.TopEq.hat_ext`: its uniqueness.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Topology

noncomputable section

namespace CobordismLurie.TopEq

attribute [local instance] singModObj isModHom_toSing

variable {G P X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y] [MulAction G P]
  [ContinuousSMul G P] [MulAction G Y] [ContinuousSMul G Y] {π : P → X}

variable (G P Y) in
/-- The associated bundle of a space with an action: the orbits of the pairs. -/
abbrev Assoc : Type := Quotient (MulAction.orbitRel G (P × Y))

/-- The class of a pair in the associated bundle. -/
abbrev assocMk (p : P) (y : Y) : Assoc G P Y := Quotient.mk _ (p, y)

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace P] [TopologicalSpace Y]
  [ContinuousSMul G P] [ContinuousSMul G Y] in
/-- Translated pairs have one class. -/
theorem assocMk_smul (g : G) (p : P) (y : Y) :
    (assocMk (g • p) (g • y) : Assoc G P Y) = assocMk p y :=
  Quotient.sound ⟨g, rfl⟩

variable (h : IsPrincipalBundle G π)

include h in
/-- **Division in the associated bundle.** The point of `Y` that pairs with a point of the bundle
to a given point of the associated bundle over the same point depends continuously on both. -/
theorem exists_divide :
    ∃ (D : Assoc G P Y → X),
      (∀ p y, D (assocMk p y) = π p) ∧ Continuous D ∧
      ∃ d : C({z : P × Assoc G P Y // π z.1 = D z.2}, Y),
        ∀ (p : P) (y : Y) (z : {z : P × Assoc G P Y // π z.1 = D z.2}),
          z.1 = (p, assocMk p y) → d z = y := by
  let D : Assoc G P Y → X := Quotient.lift (fun q : P × Y => π q.1) (by
    rintro q q' ⟨g, rfl⟩
    exact h.map_smul g q'.1)
  have hq : IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G (P × Y))) :=
    MulAction.isOpenQuotientMap_quotientMk
  have hD : Continuous D :=
    hq.isQuotientMap.continuous_iff.2 (h.continuous.comp continuous_fst)
  refine ⟨D, fun _ _ => rfl, hD, ?_⟩
  let S : Set (P × Assoc G P Y) := {z | π z.1 = D z.2}
  let Φ : P × (P × Y) → P × Assoc G P Y :=
    Prod.map id (Quotient.mk (MulAction.orbitRel G (P × Y)))
  have hΦ : IsOpenQuotientMap (S.restrictPreimage Φ) :=
    (IsOpenQuotientMap.id.prodMap hq).restrictPreimage S
  obtain ⟨τ, hτ⟩ := CobordismLow.exists_continuous_smul_eq h
    (⟨fun z : Φ ⁻¹' S => z.1.2.1, by fun_prop⟩ : C(Φ ⁻¹' S, P))
    ⟨fun z => z.1.1, by fun_prop⟩ fun z => z.2.symm
  let u : Φ ⁻¹' S → Y := fun z => τ z • z.1.2.2
  have hu : Continuous u := by fun_prop
  have huv : ∀ z z' : Φ ⁻¹' S, S.restrictPreimage Φ z = S.restrictPreimage Φ z' →
      u z = u z' := by
    intro z z' e
    obtain ⟨⟨p, q, y⟩, hz⟩ := z
    obtain ⟨⟨p', q', y'⟩, hz'⟩ := z'
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
    obtain rfl : p = p' := e₁
    obtain ⟨g, hg⟩ := Quotient.exact e₂
    have hgq : g • q' = q := congrArg Prod.fst hg
    have hgy : g • y' = y := congrArg Prod.snd hg
    have ht : τ ⟨(p, q', y'), hz'⟩ = τ ⟨(p, q, y), hz⟩ * g :=
      CobordismLow.eq_of_smul_eq_smul h (p := q') <| (hτ ⟨(p, q', y'), hz'⟩).trans <| by
        rw [mul_smul, hgq]
        exact (hτ ⟨(p, q, y), hz⟩).symm
    show τ ⟨(p, q, y), hz⟩ • y = τ ⟨(p, q', y'), hz'⟩ • y'
    rw [ht, mul_smul, hgy]
  let r : C(Φ ⁻¹' S, S) := ⟨S.restrictPreimage Φ, hΦ.continuous⟩
  have hr : IsQuotientMap r := hΦ.isQuotientMap
  have huv' : Function.FactorsThrough (⟨u, hu⟩ : C(Φ ⁻¹' S, Y)) r := fun z z' e => huv z z' e
  let d : C(S, Y) := hr.lift ⟨u, hu⟩ huv'
  refine ⟨d, fun p y z hz => ?_⟩
  have hm : ((p, (p, y)) : P × (P × Y)) ∈ Φ ⁻¹' S := rfl
  have e : z = S.restrictPreimage Φ ⟨(p, (p, y)), hm⟩ := Subtype.ext hz
  have e' := DFunLike.congr_fun (hr.lift_comp ⟨u, hu⟩ huv') ⟨(p, (p, y)), hm⟩
  rw [e]
  refine e'.trans ?_
  show τ _ • y = y
  rw [h.eq_one_of_smul_eq (hτ ⟨(p, (p, y)), hm⟩), one_smul]

omit [IsTopologicalGroup G] [ContinuousSMul G P] in
include h in
/-- A singular simplex of the base lifts to the bundle. -/
theorem exists_lift_simplex {c : SimplexCategoryᵒᵖ} (x : C(ExtSimplex c.unop.len, X)) :
    ∃ σ : C(ExtSimplex c.unop.len, P), (⟨π, h.continuous⟩ : C(P, X)).comp σ = x := by
  obtain ⟨σ, hσ⟩ := CobordismLow.exists_extSimplex_lift
    (fun b => let ⟨e, he, _⟩ := h b; ⟨e, he⟩) x
  exact ⟨σ, ContinuousMap.ext hσ⟩

include h in
/-- **The continuous extension.** -/
theorem exists_isHat {n : SimplexCategoryᵒᵖ}
    (a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n) :
    ∃ f : C(Pulled π × Simplex n.unop.len, Y), IsHat h.continuous a f ∧
      ∀ (g : G) (q q' : Pulled π) t, q'.1.1 = q.1.1 → q'.1.2 = g • q.1.2 →
        f (q', t) = g • f (q, t) := by
  let πc : C(P, X) := ⟨π, h.continuous⟩
  let val : ∀ (c : SimplexCategoryᵒᵖ), (n ⟶ c) → C(ExtSimplex c.unop.len, P) →
      C(Simplex c.unop.len, Y) :=
    fun c b σ => (TopCat.of Y).toSSetObjEquiv c (a.1.app c b σ)
  let cls : ∀ (c : SimplexCategoryᵒᵖ), (n ⟶ c) → C(ExtSimplex c.unop.len, P) →
      C(Simplex c.unop.len, Assoc G P Y) := fun c b σ =>
    ⟨fun z => assocMk (σ (ExtSimplex.ofStdSimplex z)) (val c b σ z),
      continuous_quot_mk.comp ((σ.continuous.comp (stdSimplexIncl c.unop.len).continuous).prodMk
        (val c b σ).continuous)⟩
  have hcls : ∀ c b (σ τ : C(ExtSimplex c.unop.len, P)), πc.comp σ = πc.comp τ →
      cls c b σ = cls c b τ := by
    intro c b σ τ e
    obtain ⟨g, hg⟩ := CobordismLow.exists_continuous_smul_eq h σ τ fun s =>
      DFunLike.congr_fun e s
    refine ContinuousMap.ext fun z => ?_
    have hτ : (show (ext P).obj c from τ) = smulApp (ext G) (ext P) g σ :=
      ContinuousMap.ext fun s => (hg s).symm
    show assocMk _ (val c b σ z) = assocMk _ (val c b τ z)
    rw [show val c b τ z = g (ExtSimplex.ofStdSimplex z) • val c b σ z by
      show (TopCat.of Y).toSSetObjEquiv c (a.1.app c b τ) z = _
      rw [hτ, a.2 c b g σ]
      exact toSSetObjEquiv_smulSing G Y c g _ z, ← hg, assocMk_smul]
  have hlift : ∀ (c : SimplexCategoryᵒᵖ) (x : C(ExtSimplex c.unop.len, X)),
      ∃ σ : C(ExtSimplex c.unop.len, P), πc.comp σ = x := fun c x => exists_lift_simplex h x
  choose lift hlift using hlift
  obtain ⟨H, hH⟩ := exists_realisation_prod_map (ext X) n (fun c x b => cls c b (lift c x))
    fun {c d} θ x b z => by
      let σ : C(ExtSimplex c.unop.len, P) := lift c x
      let σ' : C(ExtSimplex d.unop.len, P) := σ.comp (extSimplexMap θ.unop)
      have e : πc.comp (lift d ((ext X).map θ x)) = πc.comp σ' :=
        (hlift d _).trans (congrArg (fun u : C(ExtSimplex c.unop.len, X) =>
          u.comp (extSimplexMap θ.unop)) (hlift c x).symm)
      rw [hcls d (b ≫ θ) _ _ e]
      show assocMk _ _ = assocMk _ _
      refine congrArg₂ (fun p y => assocMk p y)
        (congrArg σ (extSimplexMap_ofStdSimplex θ.unop z)) ?_
      have := congrArg (fun φ => φ σ) (a.1.naturality θ b)
      exact (congrArg (fun y => (TopCat.of Y).toSSetObjEquiv d y z) this).trans
        (toSSet_map_apply (TopCat.of Y) θ _ z)
  obtain ⟨D, hDmk, hDc, d, hd⟩ := exists_divide (Y := Y) h
  have hDH : ∀ w, D (H w) = realisationMap X w.1 := by
    intro w
    obtain ⟨c, x, b, z, rfl⟩ := realisation_prod_surjective (ext X) n w
    rw [hH]
    refine (hDmk _ _).trans ?_
    refine Eq.trans ?_ (realisationMap_simplex X x z).symm
    exact DFunLike.congr_fun (hlift c x) _
  let ins : C(Pulled π × Simplex n.unop.len, {z : P × Assoc G P Y // π z.1 = D z.2}) :=
    ⟨fun w => ⟨(w.1.1.2, H (w.1.1.1, w.2)), w.1.2.trans (hDH (w.1.1.1, w.2)).symm⟩,
      Continuous.subtype_mk (((continuous_snd.comp continuous_subtype_val).comp
        continuous_fst).prodMk
        (H.continuous.comp (((continuous_fst.comp continuous_subtype_val).comp
          continuous_fst).prodMk continuous_snd))) _⟩
  refine ⟨d.comp ins, fun c b σ z q hq₁ hq₂ => ?_, fun g q q' t e₁ e₂ => ?_⟩
  · refine hd (σ (ExtSimplex.ofStdSimplex z)) (val c b σ z) _ (Prod.ext hq₂ ?_)
    show H (q.1.1, simplexMap b.unop z) = _
    rw [hq₁]
    exact (hH c (πc.comp σ) b z).trans (DFunLike.congr_fun (hcls c b _ σ (hlift c _)) z)
  · show d (ins (q', t)) = g • d (ins (q, t))
    obtain ⟨⟨p', y'⟩, hy'⟩ := Quotient.mk_surjective (H (q.1.1, t))
    obtain ⟨g₀, hg₀⟩ := h.exists_smul_eq (p := p') (q := q.1.2)
      ((hDmk p' y').symm.trans ((congrArg D hy').trans ((hDH _).trans q.2.symm)))
    have hy : assocMk q.1.2 (g₀ • y') = H (q.1.1, t) := by rw [← hg₀, assocMk_smul]; exact hy'
    rw [hd q.1.2 (g₀ • y') (ins (q, t)) (Prod.ext rfl hy.symm)]
    refine hd q'.1.2 _ _ (Prod.ext rfl ?_)
    show H (q'.1.1, t) = _
    rw [e₁, e₂, assocMk_smul, hy]

omit [TopologicalSpace G] [IsTopologicalGroup G] [ContinuousSMul G P] [ContinuousSMul G Y] in
/-- Auxiliary: over the image of a simplex of the base every point of the pulled-back bundle is a
translate of the point of a lift. -/
theorem exists_translate {c : SimplexCategoryᵒᵖ} {σ : C(ExtSimplex c.unop.len, P)}
    {z : Simplex c.unop.len} (q : Pulled π)
    (hfree : ∀ {p p' : P}, π p = π p' → ∃ g : G, g • p = p')
    (hq : realisationMap X q.1.1 = π (σ (ExtSimplex.ofStdSimplex z))) :
    ∃ (g : G) (q₀ : Pulled π), q₀.1.1 = q.1.1 ∧ q₀.1.2 = σ (ExtSimplex.ofStdSimplex z) ∧
      q.1.2 = g • q₀.1.2 := by
  obtain ⟨g, hg⟩ := hfree (hq.symm.trans q.2.symm)
  exact ⟨g, ⟨(q.1.1, σ (ExtSimplex.ofStdSimplex z)), hq.symm⟩, rfl, rfl, hg.symm⟩

include h in
/-- **The extension is unique.** -/
theorem hat_ext {n : SimplexCategoryᵒᵖ} {f f' : C(Pulled π × Simplex n.unop.len, Y)}
    (hf : ∀ (g : G) (q q' : Pulled π) t, q'.1.1 = q.1.1 → q'.1.2 = g • q.1.2 →
      f (q', t) = g • f (q, t))
    (hf' : ∀ (g : G) (q q' : Pulled π) t, q'.1.1 = q.1.1 → q'.1.2 = g • q.1.2 →
      f' (q', t) = g • f' (q, t))
    {a : ((equivariantHom (ext G) (ext P) (sing Y)).toSSet).obj n}
    (ha : IsHat h.continuous a f) (ha' : IsHat h.continuous a f') : f = f' := by
  refine ContinuousMap.ext fun ⟨q, t⟩ => ?_
  obtain ⟨c, x, b, z, e⟩ := realisation_prod_surjective (ext X) n (q.1.1, t)
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  obtain ⟨σ, hσ⟩ := exists_lift_simplex h (c := c) x
  subst hσ
  obtain ⟨g, q₀, h₁, h₂, h₃⟩ := exists_translate (G := G) (σ := σ) (z := z) q
    (fun e => h.exists_smul_eq e)
    ((congrArg (realisationMap X) e₁.symm).trans (realisationMap_simplex X _ z))
  obtain rfl : simplexMap b.unop z = t := e₂
  rw [hf g q₀ q _ h₁.symm h₃, hf' g q₀ q _ h₁.symm h₃,
    ha c b σ z q₀ (h₁.trans e₁.symm) h₂, ha' c b σ z q₀ (h₁.trans e₁.symm) h₂]

end CobordismLurie.TopEq
