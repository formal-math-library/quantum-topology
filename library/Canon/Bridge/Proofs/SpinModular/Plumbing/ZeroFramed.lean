import Canon.Bridge.Proofs.SpinModular.Pair.LoopReversal
import Canon.Bridge.Proofs.SpinModular.Plumbing.Framing

/-!
# Coloured links of space with framing numbers zero

The value of a coloured link of space with framing numbers zero is an isotopy invariant.  The value
for any framing is this one times the twists of the colours to the framing numbers, and a component
may be run backwards in the dual colour.

## Main definitions

* `Canon.RibbonValue.zeroFramedValue`

## Main results

* `Canon.RibbonValue.colouredValue_eq_prod_zpow_mul_zeroFramedValue`
* `Canon.RibbonValue.zeroFramedValue_eq_of_isotopicB`
* `Canon.RibbonValue.zeroFramedValue_reorient`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

universe w v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The empty graph has no points. -/
theorem image_emptyGraph (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] : (emptyGraph C).1.image = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rcases hx with hx | hx <;> obtain ⟨a, -⟩ := mem_iUnion.1 hx
  exacts [a.elim (fun a => a.elim0) fun a => a.elim0, a.elim0]

/-- A framing number depends on its component alone. -/
theorem framingNumber_congr {F G : SpatialFramedLink} {i : Fin F.numComponents}
    {j : Fin G.numComponents} (hc : F.curve i = G.curve j) (hf : F.framing i = G.framing j) :
    F.framingNumber i = G.framingNumber j := by
  have hp : F.pushOff i = G.pushOff j := funext₂ fun ε t => by
    simp only [SpatialFramedLink.pushOff, hc, hf]
  simp only [SpatialFramedLink.framingNumber, hc, hp]

variable {n : ℕ} (K : Knot.Link (𝓡 3) E3 n)

/-- The link with some framing of framing numbers zero. -/
def zeroFramed : SpatialFramedLink :=
  have h := SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne fun _ => 0
  ⟨K.toPeriodOne, h.choose, h.choose_spec.choose⟩

/-- The framing numbers are zero. -/
theorem framingNumber_zeroFramed (i : Fin n) : (zeroFramed K).framingNumber i = 0 :=
  (SpatialFramedLink.exists_framingNumber_eq_apply K.toPeriodOne
    fun _ => 0).choose_spec.choose_spec i

variable {K} in
/-- Components are reversed alike in both periods. -/
theorem reverseComponents_toPeriodOne_curve (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    (K.toPeriodOne.reverseComponents ε).curve i t = K.reorient ε i (2 * π * t) := by
  show (if ε i then K i (2 * π * -t) else K i (2 * π * t)) =
    K i (Knot.Link.flip (ε i) (2 * π * t))
  cases ε i
  · rfl
  · rw [mul_neg]
    rfl

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C]
  [HasScalarEnd_o k (𝟙_ C)]

/-- The value of a link of space with framing numbers zero in given colours. -/
def zeroFramedValue (c : Fin n → C) : k := colouredValue k (zeroFramed K) c

variable {K k}

/-- The value of a coloured link depends on its bands alone. -/
theorem colouredValue_congr {F G : SpatialFramedLink}
    (e : Fin F.numComponents ≃ Fin G.numComponents)
    (hc : ∀ i t, G.curve (e i) t = F.curve i t) (hf : ∀ i t, G.framing (e i) t = F.framing i t)
    (c : Fin F.numComponents → C) : colouredValue k F c = colouredValue k G (c ∘ e.symm) :=
  value_eq_of_isIsotopic (withLoops_isIsotopic_reindex (L := F.toFramedLink) (L' := G.toFramedLink)
    e (fun i => funext fun t => Bundle.TotalSpace.ext (hc i t) (heq_of_eq (hf i t))) c _ _)

/-- **The value for any framing.** -/
theorem colouredValue_eq_prod_zpow_mul_zeroFramedValue [MonoidalPreadditive C] [MonoidalLinear k C]
    {F : SpatialFramedLink} (e : Fin F.numComponents ≃ Fin n)
    (hF : ∀ i t, F.curve i t = K (e i) (2 * π * t)) (c : Fin F.numComponents → C)
    [hs : ∀ i, HasScalarEnd_o k (c i)] :
    colouredValue k F c =
      (∏ i, twistScalar k (c i) ^ F.framingNumber i) * zeroFramedValue K k (c ∘ e.symm) := by
  have hcurve : ∀ i : Fin n, K.toPeriodOne.curve i = F.curve (e.symm i) := fun i =>
    funext fun t => ((hF _ t).trans (by rw [e.apply_symm_apply]; rfl)).symm
  have hv : ∀ i : Fin n, IsFraming (K.toPeriodOne.curve i) (F.framing (e.symm i)) := fun i =>
    hcurve i ▸ F.isFraming (e.symm i)
  set G : SpatialFramedLink := ⟨K.toPeriodOne, fun i => F.framing (e.symm i), hv⟩
  have hn : ∀ i : Fin n, G.framingNumber i = F.framingNumber (e.symm i) := fun i =>
    framingNumber_congr (F := G) (G := F) (j := e.symm i) (hcurve i) rfl
  refine (colouredValue_congr (G := G) e (fun i t => (hF i t).symm)
    (fun i t => congrArg (F.framing · t) (e.symm_apply_apply i)) c).trans
    ((colouredValue_eq_prod_zpow_mul (M := K.toPeriodOne) hv (zeroFramed K).isFraming
      (c ∘ e.symm) (hs := fun i => hs (e.symm i))).trans
      (congrArg (· * _) (Fintype.prod_equiv e.symm _ _ fun i => ?_)))
  exact congrArg (twistScalar k (c (e.symm i)) ^ ·)
    ((congrArg₂ (· - ·) (hn i) (framingNumber_zeroFramed K i)).trans (sub_zero _))

/-- **The value for framing numbers zero.** -/
theorem colouredValue_eq_zeroFramedValue [MonoidalPreadditive C] [MonoidalLinear k C]
    {F : SpatialFramedLink} (e : Fin F.numComponents ≃ Fin n)
    (hF : ∀ i t, F.curve i t = K (e i) (2 * π * t)) (h0 : ∀ i, F.framingNumber i = 0)
    (c : Fin F.numComponents → C) [hs : ∀ i, HasScalarEnd_o k (c i)] :
    colouredValue k F c = zeroFramedValue K k (c ∘ e.symm) := by
  rw [colouredValue_eq_prod_zpow_mul_zeroFramedValue e hF,
    Finset.prod_eq_one fun i _ => by rw [h0, zpow_zero], one_mul]

/-- **Isotopic links have one value.** -/
theorem zeroFramedValue_eq_of_isotopicB [MonoidalPreadditive C] [MonoidalLinear k C]
    {K' : Knot.Link (𝓡 3) E3 n} (h : K.IsotopicB K') (c : Fin n → C)
    [hc : ∀ i, HasScalarEnd_o k (c i)] : zeroFramedValue K k c = zeroFramedValue K' k c := by
  refine (colouredValue_eq_of_isotopicB h (zeroFramed K).isFraming (zeroFramed K').isFraming
    c).trans ((congrArg (· * _) (Finset.prod_eq_one fun i _ => ?_)).trans (one_mul _))
  exact (congrArg (twistScalar k (c i) ^ ·) ((congrArg₂ (· - ·) (framingNumber_zeroFramed K i)
    (framingNumber_zeroFramed K' i)).trans (sub_zero _))).trans (zpow_zero _)

/-- **A component run backwards in the dual colour keeps the value.** -/
theorem zeroFramedValue_reorient [MonoidalPreadditive C] [MonoidalLinear k C]
    (ε : Fin n → Bool) (c c' : Fin n → C) [hc : ∀ i, HasScalarEnd_o k (c' i)]
    (e : ∀ i, Nonempty (c i ≅ bif ε i then ((c' i)ᘁ : C) else c' i)) :
    zeroFramedValue (K.reorient ε) k c' = zeroFramedValue K k c := by
  exact (colouredValue_eq_zeroFramedValue (K := K.reorient ε)
    (F := (zeroFramed K).reverseComponents ε) (Equiv.refl (Fin n))
    (reverseComponents_toPeriodOne_curve ε)
    (fun i => ((zeroFramed K).framingNumber_reverseComponents ε i).trans
      (framingNumber_zeroFramed K i)) c' (hs := hc)).symm.trans
    (value_withLoops_reverse (emptyGraph C) rfl rfl (zeroFramed K) ε c c' e
      (disjoint_emptyGraph _) (disjoint_emptyGraph _))

/-- The numbering of the components does not matter. -/
theorem zeroFramedValue_reindex [MonoidalPreadditive C] [MonoidalLinear k C]
    (σ : Equiv.Perm (Fin n)) (c : Fin n → C) [hc : ∀ i, HasScalarEnd_o k (c i)] :
    zeroFramedValue (K.reindex σ) k (c ∘ σ) = zeroFramedValue K k c := by
  refine (colouredValue_eq_zeroFramedValue (K := K) (F := zeroFramed (K.reindex σ)) σ
    (fun _ _ => rfl) (framingNumber_zeroFramed _) (c ∘ σ) (hs := fun i => hc (σ i))).trans
    (congrArg (zeroFramedValue K k) (funext fun i => congrArg c (σ.apply_symm_apply i)))

end Canon.RibbonValue

end
