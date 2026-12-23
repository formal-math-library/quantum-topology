/-
The end of relations between crossed sets as a BP Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation.Hopf

/-!
# The end of relations between crossed sets as a BP Hopf algebra

With the form at the pairs with neutral second entry, the element of the pairs with neutral first
entry, the ribbon morphism `(h, g) ↦ (h, g h)` and its copairing the pairs are a BP Hopf algebra in
a braided category whose braiding is not symmetric.

* `CategoryTheory.CrossedSetRel.pairBP`: the structure.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory.CrossedSetRel

variable {G : Type} [Group G]

open BPHopfObj in
theorem insertCopairing_rel (p : (pairs G ⊗ pairs G).carrier)
    (q : ((pairs G ⊗ pairs G) ⊗ (pairs G ⊗ pairs G)).carrier) :
    (insertCopairing (pairCopairing (G := G))).rel p q ↔
      q.1.1 = p.1 ∧ q.2.2 = p.2 ∧
        q.1.2.1 = q.2.1.2 * q.2.1.1 * q.2.1.2⁻¹ * q.2.1.1⁻¹ * q.2.1.2⁻¹ ∧
          q.1.2.2 = q.2.1.2 * q.2.1.1⁻¹ * q.2.1.2⁻¹ := by
  obtain ⟨⟨⟨a, b⟩, c, d⟩, ⟨e, f⟩, r, t⟩ := q
  obtain ⟨⟨h, g⟩, h', g'⟩ := p
  simp [insertCopairing]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, hp⟩
    exact ⟨⟨congrArg (fun z => z.1.1) hp, congrArg (fun z => z.1.2) hp⟩, ⟨rfl, rfl⟩,
      congrArg (fun z => z.2.1) hp, congrArg (fun z => z.2.2) hp⟩
  · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl⟩

open BPHopfObj in
theorem monodromy_rel (p q : (pairs G ⊗ pairs G).carrier) : letI := pairHopf (G := G);
    (monodromy pairCopairing).rel p q ↔
      (q.1.1 = p.1.1⁻¹ * (p.2.2 * p.2.1 * p.2.2⁻¹) * p.1.1 * (p.2.2 * p.2.1 * p.2.2⁻¹)⁻¹ * p.1.1 ∧
        q.1.2 = p.1.2 * (p.1.1⁻¹ * (p.2.2 * p.2.1 * p.2.2⁻¹)⁻¹ * p.1.1)) ∧
      q.2.1 = p.2.1 ∧ q.2.2 = p.1.1⁻¹ * p.2.2 :=
  pairMonodromy_rel p q

open BPHopfObj in
theorem leftCoaction_rel (p : (pairs G).carrier) (q : (pairs G ⊗ pairs G).carrier) :
    letI := pairHopf (G := G);
    (leftCoaction pairCopairing).rel p q ↔ q.2.1 = p.1 ∧
      q.1.1 = q.2.2 * p.1 * q.2.2⁻¹ * p.2 * p.1⁻¹ * q.2.2⁻¹ ∧
        q.1.2 = q.2.2 * p.1⁻¹ * q.2.2⁻¹ :=
  pairLeftCoaction_rel p q

open BPHopfObj in
theorem rightCoaction_rel (p : (pairs G).carrier) (q : (pairs G ⊗ pairs G).carrier) :
    letI := pairHopf (G := G);
    (rightCoaction pairCopairing).rel p q ↔ q.2.2 = p.1⁻¹ ∧
      q.1.1 = q.2.2 * q.2.1 * q.2.2⁻¹ * q.2.1⁻¹ * q.2.2⁻¹ ∧
        q.1.2 = p.2 * q.2.2 * q.2.1⁻¹ * q.2.2⁻¹ :=
  pairRightCoaction_rel p q

open BPHopfObj in
theorem pair_copairing_comul : (pairCopairing (G := G)) ≫ pairs G ◁ pairComul =
    pairCopairing ≫ insertCopairing pairCopairing ≫ pairMul ▷ (pairs G ⊗ pairs G) := by
  ext ⟨⟩ ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩
  simp [commutator, insertCopairing_rel]
  constructor
  · rintro ⟨x, ⟨rfl, rfl⟩, rfl, rfl⟩
    refine ⟨e, f, _, _, ?_, ⟨?_, ?_⟩, rfl⟩ <;> group
  · rintro ⟨e', f', c', d', h₁, ⟨rfl, rfl⟩, hp⟩
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ : (c = c' ∧ d = d') ∧ e = e' ∧ f = f' :=
      ⟨⟨congrArg (fun z => z.1.1) hp, congrArg (fun z => z.1.2) hp⟩,
        congrArg (fun z => z.2.1) hp, congrArg (fun z => z.2.2) hp⟩
    have hd := congrArg (·⁻¹) h₁
    group at hd
    refine ⟨e * f * e⁻¹ * f⁻¹ * c * (f * e * f⁻¹), ⟨?_, ?_⟩, ?_, ?_⟩ <;>
      (try rw [hd]) <;> group

open BPHopfObj in
theorem pair_ribbonInv_comul : letI := pairHopf (G := G);
    (pairRibbon (G := G)).inv ≫ pairComul = pairComul ≫ (β_ (pairs G) (pairs G)).inv ≫
      monodromy pairCopairing ≫ (pairRibbon.inv ⊗ₘ pairRibbon.inv) := by
  ext ⟨h, g⟩ ⟨⟨a, b⟩, c, d⟩
  simp [commutator, monodromy_rel, smul_pairs]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨c⁻¹ * h, ⟨?_, ?_⟩, ?_, ?_⟩ <;> group
  · rintro ⟨x, ⟨rfl, rfl⟩, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> group

open BPHopfObj in
theorem monodromy_braiding_rel (p q : (pairs G ⊗ pairs G).carrier) :
    letI := pairHopf (G := G);
    (monodromy pairCopairing ≫ (β_ (pairs G) (pairs G)).inv ≫ monodromy pairCopairing).rel p q ↔
      let a := p.1.1; let b := p.1.2; let c := p.2.1; let d := p.2.2
      let z := (a⁻¹ * (d * c⁻¹ * d⁻¹) * a * b)
      (q.1.1 = z * a * z⁻¹ * c * (z * a⁻¹ * z⁻¹) ∧
        q.1.2 = a⁻¹ * d * (z * a⁻¹ * z⁻¹)) ∧
      q.2.1 = c * a * c⁻¹ ∧ q.2.2 = z * c⁻¹ := by
  obtain ⟨⟨e, f⟩, r, t⟩ := q
  obtain ⟨⟨a, b⟩, c, d⟩ := p
  simp [monodromy_rel, smul_pairs]
  constructor <;>
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> group

open BPHopfObj in
theorem pair_braiding_eq : letI := pairHopf (G := G);
    braidingComposite pairAntipode pairCopairing = (β_ (pairs G) (pairs G)).hom := by
  ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨e, f⟩, r, t⟩
  simp only [braidingComposite, mul_eq, braidingShape_rel, monodromy_braiding_rel,
    leftCoaction_rel, rightCoaction_rel]
  simp [commutator, smul_pairs]
  constructor
  · rintro ⟨x, y, ⟨h₁, he, hf⟩, hy, hr, ht⟩
    obtain rfl : y = c * a⁻¹ * c⁻¹ := by rw [hy]; group
    have hx := congrArg (· * b) h₁
    group at hx
    obtain rfl : x = a⁻¹ * (d * c * d⁻¹) * a * b := by rw [hx]; group
    subst e f r t
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> group
  · rintro ⟨⟨he, hf⟩, hr, ht⟩
    subst e f r t
    refine ⟨a⁻¹ * (d * c * d⁻¹) * a * b, c * a⁻¹ * c⁻¹, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> group

/-- The pairs as a BP Hopf algebra. -/
def pairBP (G : Type) [Group G] : BPHopfObj (pairs G) :=
  letI := pairHopf (G := G)
  { hopf := pairHopf
    antipodeInv := pairAntipodeInv
    antipode_antipodeInv := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [antipode_eq, commutator]
      constructor
      · rintro ⟨e, e'⟩
        have hd := congrArg₂ (fun u v : G => u * v⁻¹ * u⁻¹) e e'
        group at hd
        subst hd
        have hc := congrArg (fun z => d⁻¹ * z * d) e
        group at hc
        exact ⟨by simpa using hc, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
    antipodeInv_antipode := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [antipode_eq, commutator]
      constructor
      · rintro ⟨x, y, ⟨rfl, rfl⟩, rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨c * d * c⁻¹ * d⁻¹ * c⁻¹, c * d⁻¹ * c⁻¹, ⟨?_, ?_⟩, ?_, ?_⟩ <;> group
    integral := pairForm
    cointegral := pairElement
    ribbon := pairRibbon
    copairing := pairCopairing
    comul_integral := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [one_eq, comul_eq, commutator]
      constructor
      · rintro ⟨rfl, x, rfl, -⟩
        exact ⟨rfl, by group⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, c⁻¹ * a, by group, by group⟩
    cointegral_mul := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [mul_eq, counit_eq]
      constructor
      · rintro ⟨rfl, e, -⟩
        have := congrArg (fun z => b⁻¹ * z * b) e
        group at this
        exact ⟨this.symm, this.symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, by group, d * b⁻¹, by group⟩
    cointegral_integral := by
      ext ⟨⟩ ⟨⟩
      simp
    cointegral_antipode := by
      ext ⟨⟩ ⟨c, d⟩
      simp [antipode_eq, commutator]
      exact fun _ => ⟨d⁻¹, (inv_inv d).symm⟩
    antipode_integral := by
      ext ⟨a, b⟩ ⟨⟩
      simp [antipode_eq, commutator]
      constructor
      · intro e
        have := congrArg (fun z => (b * a)⁻¹ * z * (b * a)) e
        group at this
        simpa using this.symm
      · rintro rfl
        group
    ribbon_antipode := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [antipode_eq, commutator]
      refine and_congr ?_ ?_ <;> group
    ribbon_counit := by
      ext ⟨a, b⟩ ⟨⟩
      simp [counit_eq]
    ribbon_mul := by
      ext ⟨⟨a, b⟩, c, d⟩ ⟨e, f⟩
      simp [mul_eq]
      rintro rfl rfl
      group
    copairing_eq := by
      ext ⟨⟩ ⟨⟨a, b⟩, c, d⟩
      simp [one_eq, comul_eq, commutator]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨c * d⁻¹, ⟨?_, ?_⟩, ?_⟩ <;> group
      · rintro ⟨x, ⟨rfl, rfl⟩, rfl⟩
        constructor <;> group
    copairing_comul := pair_copairing_comul
    ribbonInv_comul := pair_ribbonInv_comul
    braiding_eq := pair_braiding_eq }

end CategoryTheory.CrossedSetRel
