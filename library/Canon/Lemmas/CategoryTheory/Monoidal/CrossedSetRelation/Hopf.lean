/-
The Hopf algebra of pairs in relations between crossed sets.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation.End
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# The Hopf algebra of pairs in relations between crossed sets

The pairs are a Hopf algebra with invertible antipode in a braided category whose braiding is not
symmetric.  The copairing of the ribbon morphism gives a monodromy and two coactions; for the
symmetric group on three letters the equations that these satisfy fail once a braiding is put in
place of its inverse.

* `CategoryTheory.CrossedSetRel.pairHopf`: the Hopf algebra.
* `CategoryTheory.CrossedSetRel.pairs_braiding_ne_inv`: the braiding is not its own inverse.
* `CategoryTheory.CrossedSetRel.not_ribbonInv_comul_braiding` and
  `CategoryTheory.CrossedSetRel.not_braiding_eq_braiding`: the equations with the braiding in place
  of its inverse fail.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace CategoryTheory.CrossedSetRel

variable {G : Type} [Group G]

theorem smul_pairs (k : G) (p : G × G) :
    @HSMul.hSMul G (G × G) (G × G) (@instHSMul G (pairs G).carrier (mulAction (pairs G)).toSMul)
      k p = ((k * p.1 * k⁻¹, k * p.2 * k⁻¹) : G × G) :=
  rfl

/-- The inverse of the antipode. -/
def pairAntipodeInv : pairs G ⟶ pairs G :=
  ⟨fun (p : G × G) (r : G × G) => (pairAntipode (G := G)).rel r p,
    fun k (p : G × G) (r : G × G) e => (pairAntipode (G := G)).invariant k r p e,
    fun (p : G × G) (r : G × G) e => ((pairAntipode (G := G)).deg_eq r p e).symm⟩

@[simp]
theorem pairAntipodeInv_rel (p r : G × G) :
    (pairAntipodeInv (G := G)).rel p r ↔
      p.1 = r.2 * r.1⁻¹ * r.2⁻¹ ∧ p.2 = commutator r.1 r.2 * r.2⁻¹ :=
  Iff.rfl

/-- The copairing of the ribbon morphism. -/
def pairCopairing : 𝟙_ (CrossedSetRel G) ⟶ pairs G ⊗ pairs G :=
  ⟨fun _ (q : (G × G) × G × G) => q.1.1 = q.2.2 * q.2.1 * q.2.2⁻¹ * q.2.1⁻¹ * q.2.2⁻¹ ∧
      q.1.2 = q.2.2 * q.2.1⁻¹ * q.2.2⁻¹,
    fun k _ (q : (G × G) × G × G) ⟨e, e'⟩ =>
      show k * q.1.1 * k⁻¹ = k * q.2.2 * k⁻¹ * (k * q.2.1 * k⁻¹) * (k * q.2.2 * k⁻¹)⁻¹ *
          (k * q.2.1 * k⁻¹)⁻¹ * (k * q.2.2 * k⁻¹)⁻¹ ∧
        k * q.1.2 * k⁻¹ = k * q.2.2 * k⁻¹ * (k * q.2.1 * k⁻¹)⁻¹ * (k * q.2.2 * k⁻¹)⁻¹ by
        rw [e, e']; refine ⟨?_, ?_⟩ <;> group,
    fun _ (q : (G × G) × G × G) ⟨e, e'⟩ =>
      show q.1.2 * q.1.1 * q.1.2⁻¹ * q.1.1⁻¹ * (q.2.2 * q.2.1 * q.2.2⁻¹ * q.2.1⁻¹) = 1 by
        rw [e, e']; group⟩

@[simp]
theorem pairCopairing_rel (u : PUnit) (q : (G × G) × G × G) :
    (pairCopairing (G := G)).rel u q ↔
      q.1.1 = q.2.2 * q.2.1 * q.2.2⁻¹ * q.2.1⁻¹ * q.2.2⁻¹ ∧
        q.1.2 = q.2.2 * q.2.1⁻¹ * q.2.2⁻¹ :=
  Iff.rfl

/-- The pairs as a bimonoid. -/
abbrev pairBimon : BimonObj (pairs G) :=
  { one := pairOne
    mul := pairMul
    one_mul := by
      have h := (pairEnd_hopf (G := G)).2.2.1.1
      rw [Iso.inv_comp_eq, Category.comp_id] at h
      exact h
    mul_one := by
      have h := (pairEnd_hopf (G := G)).2.2.1.2
      rw [Iso.inv_comp_eq, Category.comp_id] at h
      exact h
    mul_assoc := (pairEnd_hopf (G := G)).1
    counit := pairCounit
    comul := pairComul
    counit_comul := by
      rw [← cancel_mono (λ_ (pairs G)).hom, Category.assoc, Iso.inv_hom_id]
      exact (pairEnd_hopf (G := G)).2.2.2.1.1
    comul_counit := by
      rw [← cancel_mono (ρ_ (pairs G)).hom, Category.assoc, Iso.inv_hom_id]
      exact (pairEnd_hopf (G := G)).2.2.2.1.2
    comul_assoc := (pairEnd_hopf (G := G)).2.1.symm
    mul_comul := by
      ext ⟨⟨a, b⟩, c, d⟩ ⟨⟨e, f⟩, r, t⟩
      simp [tensorμ, commutator]
      simp [smul_pairs]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨?_, ?_, ?_, rfl⟩ <;> group
      · rintro ⟨h, rfl, rfl, rfl⟩
        refine ⟨?_, rfl, by group, by group⟩
        have := congrArg (fun z => (b * (d * r * d⁻¹) * b⁻¹ * (d * (r⁻¹ * d⁻¹)))⁻¹ * z *
          (d * r * d⁻¹ * (b * (d * (r⁻¹ * d⁻¹) * b⁻¹)))⁻¹ * (d * r * d⁻¹)) h
        group at this
        rw [← this]; group
    one_comul := by
      ext ⟨⟩ ⟨⟨e, f⟩, r, t⟩
      simp [MonObj.tensorObj.one_def, commutator]
      show _ ↔ f = 1 ∧ t = 1
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, e * r, by group⟩⟩
    mul_counit := by
      ext ⟨⟨a, b⟩, c, d⟩ ⟨⟩
      simp
      constructor
      · rintro ⟨rfl, rfl⟩
        simp
      · rintro ⟨rfl, rfl⟩
        simp
    one_counit := by
      ext ⟨⟩ ⟨⟩
      simp }

/-- The pairs as a Hopf algebra. -/
abbrev pairHopf : HopfObj (pairs G) :=
  { pairBimon (G := G) with
    antipode := pairAntipode
    antipode_left := (pairEnd_hopf (G := G)).2.2.2.2.1
    antipode_right := (pairEnd_hopf (G := G)).2.2.2.2.2 }

theorem mul_eq : letI := pairHopf (G := G); μ[pairs G] = pairMul := rfl
theorem one_eq : letI := pairHopf (G := G); η[pairs G] = pairOne := rfl
theorem comul_eq : letI := pairHopf (G := G); Δ[pairs G] = pairComul := rfl
theorem counit_eq : letI := pairHopf (G := G); ε[pairs G] = pairCounit := rfl
theorem antipode_eq : letI := pairHopf (G := G);
    HopfObj.antipode (X := pairs G) = pairAntipode := rfl


theorem pairMonodromy_rel (p q : (pairs G ⊗ pairs G).carrier) :
    ((((ρ_ (pairs G)).inv ≫ pairs G ◁ pairCopairing ≫ (α_ (pairs G) (pairs G) (pairs G)).inv) ▷
      pairs G ≫ (α_ (pairs G ⊗ pairs G) (pairs G) (pairs G)).hom) ≫ (pairMul ⊗ₘ pairMul)).rel p q ↔
      (q.1.1 = p.1.1⁻¹ * (p.2.2 * p.2.1 * p.2.2⁻¹) * p.1.1 * (p.2.2 * p.2.1 * p.2.2⁻¹)⁻¹ * p.1.1 ∧
        q.1.2 = p.1.2 * (p.1.1⁻¹ * (p.2.2 * p.2.1 * p.2.2⁻¹)⁻¹ * p.1.1)) ∧
      q.2.1 = p.2.1 ∧ q.2.2 = p.1.1⁻¹ * p.2.2 := by
  obtain ⟨⟨e, f⟩, r, t⟩ := q
  obtain ⟨⟨a, b⟩, c, d⟩ := p
  simp
  constructor
  · rintro ⟨x, ⟨ha, rfl⟩, rfl, rfl, rfl⟩
    obtain rfl : a = x⁻¹ := by rw [← ha]; group
    refine ⟨⟨?_, ?_⟩, rfl, ?_⟩ <;> group
  · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    refine ⟨a⁻¹, ⟨?_, rfl⟩, ?_, ?_, ?_⟩ <;> group

theorem pairLeftCoaction_rel (p : (pairs G).carrier) (q : (pairs G ⊗ pairs G).carrier) :
    ((λ_ (pairs G)).inv ≫ pairCopairing ▷ pairs G ≫ (α_ (pairs G) (pairs G) (pairs G)).hom ≫
      pairs G ◁ pairMul).rel p q ↔ q.2.1 = p.1 ∧
      q.1.1 = q.2.2 * p.1 * q.2.2⁻¹ * p.2 * p.1⁻¹ * q.2.2⁻¹ ∧
        q.1.2 = q.2.2 * p.1⁻¹ * q.2.2⁻¹ := by
  obtain ⟨⟨e, f⟩, r, t⟩ := q
  obtain ⟨h, g⟩ := p
  simp
  rintro rfl
  constructor
  · rintro ⟨x, ⟨rfl, rfl⟩, rfl⟩
    constructor <;> group
  · rintro ⟨rfl, rfl⟩
    refine ⟨t * g⁻¹, ⟨?_, ?_⟩, ?_⟩ <;> group

theorem pairRightCoaction_rel (p : (pairs G).carrier) (q : (pairs G ⊗ pairs G).carrier) :
    ((ρ_ (pairs G)).inv ≫ pairs G ◁ pairCopairing ≫ (α_ (pairs G) (pairs G) (pairs G)).inv ≫
      pairMul ▷ pairs G).rel p q ↔ q.2.2 = p.1⁻¹ ∧
      q.1.1 = q.2.2 * q.2.1 * q.2.2⁻¹ * q.2.1⁻¹ * q.2.2⁻¹ ∧
        q.1.2 = p.2 * q.2.2 * q.2.1⁻¹ * q.2.2⁻¹ := by
  obtain ⟨⟨e, f⟩, r, t⟩ := q
  obtain ⟨h, g⟩ := p
  simp
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, rfl, ?_⟩ <;> group
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, rfl, ?_⟩ <;> group

theorem braidingShape_rel (L R : pairs G ⟶ pairs G ⊗ pairs G) (S : pairs G ⟶ pairs G)
    (M N : pairs G ⊗ pairs G ⟶ pairs G ⊗ pairs G) (m : pairs G ⊗ pairs G ⟶ pairs G)
    (p q : (pairs G ⊗ pairs G).carrier) :
    ((L ⊗ₘ R) ≫ (α_ (pairs G) (pairs G) (pairs G ⊗ pairs G)).hom ≫
      pairs G ◁ (α_ (pairs G) (pairs G) (pairs G)).inv ≫ (S ⊗ₘ (M ≫ N ⊗ₘ S)) ≫
      pairs G ◁ (α_ (pairs G) (pairs G) (pairs G)).hom ≫
      (α_ (pairs G) (pairs G) (pairs G ⊗ pairs G)).inv ≫ (m ⊗ₘ m)).rel p q ↔
    ∃ l r k u v, L.rel p.1 l ∧ R.rel p.2 r ∧ (M ≫ N).rel (l.2, r.1) k ∧ S.rel l.1 u ∧
      S.rel r.2 v ∧ m.rel (u, k.1) q.1 ∧ m.rel (k.2, v) q.2 := by
  simp
  constructor
  · rintro ⟨a, b, a', b', c, d, c', d', ⟨hL, hR⟩, u, u', k₁, k₂, k₃, k₄, v, v', ⟨hu, hk, hv⟩,
      h₁, h₂⟩
    exact ⟨a, b, a', b', hL, c, d, c', d', hR, k₁, k₂, k₃, k₄, hk, u, u', hu, v, v', hv, h₁, h₂⟩
  · rintro ⟨a, b, a', b', hL, c, d, c', d', hR, k₁, k₂, k₃, k₄, hk, u, u', hu, v, v', hv, h₁, h₂⟩
    exact ⟨a, b, a', b', c, d, c', d', ⟨hL, hR⟩, u, u', k₁, k₂, k₃, k₄, v, v', ⟨hu, hk, hv⟩,
      h₁, h₂⟩

/-- The braiding of the pairs over the symmetric group on three letters is not its own inverse. -/
theorem pairs_braiding_ne_inv :
    (β_ (pairs (Equiv.Perm (Fin 3))) (pairs (Equiv.Perm (Fin 3)))).hom ≠
      (β_ (pairs (Equiv.Perm (Fin 3))) (pairs (Equiv.Perm (Fin 3)))).inv := fun e => by
  have := congrArg (fun r => Hom.rel r
    (((1 : Equiv.Perm (Fin 3)), Equiv.swap (1 : Fin 3) 2), (Equiv.swap (1 : Fin 3) 2,
      Equiv.swap (0 : Fin 3) 1))
    ((Equiv.swap (1 : Fin 3) 2, Equiv.swap (0 : Fin 3) 1),
      ((1 : Equiv.Perm (Fin 3)), Equiv.swap (1 : Fin 3) 2))) e
  simp [smul_pairs] at this
  revert this
  decide

/-- Axiom (r8) fails with the braiding in place of its inverse. -/
theorem not_ribbonInv_comul_braiding :
    let X := pairs (Equiv.Perm (Fin 3))
    let m := (((ρ_ X).inv ≫ X ◁ pairCopairing ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom) ≫
      (pairMul ⊗ₘ pairMul)
    ¬ (pairRibbon (G := Equiv.Perm (Fin 3))).inv ≫ pairComul =
      pairComul ≫ (β_ (pairs (Equiv.Perm (Fin 3))) (pairs (Equiv.Perm (Fin 3)))).hom ≫
        m ≫ (pairRibbon.inv ⊗ₘ pairRibbon.inv) := by
  intro X m e
  have hm : ∀ p q : (X ⊗ X).carrier, m.rel p q ↔ _ := fun p q => pairMonodromy_rel p q
  clear_value m
  let s : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have := congrArg (fun r => Hom.rel r ((1 : Equiv.Perm (Fin 3)), s) ((s, t), t, s)) e
  simp [s, t, commutator, hm, smul_pairs] at this
  obtain ⟨a, -, hc, hd⟩ := this.1 (by decide)
  group at hc hd
  simp only [zpow_neg_one] at hc hd
  revert a
  decide

/-- Axiom (r9) fails with the braiding in place of its inverse. -/
theorem not_braiding_eq_braiding :
    let X := pairs (Equiv.Perm (Fin 3))
    let w : 𝟙_ (CrossedSetRel (Equiv.Perm (Fin 3))) ⟶ X ⊗ X := pairCopairing
    let m := (((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom) ≫
      (pairMul ⊗ₘ pairMul)
    let l := (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ pairMul
    let r := (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ pairMul ▷ X
    ¬ (l ⊗ₘ r) ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ (α_ X X X).inv ≫
      (pairAntipode ⊗ₘ ((m ≫ (β_ X X).hom ≫ m) ⊗ₘ pairAntipode)) ≫
        X ◁ (α_ X X X).hom ≫ (α_ X X (X ⊗ X)).inv ≫ (pairMul ⊗ₘ pairMul) =
      (β_ X X).hom := fun e => by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let u : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let X := pairs (Equiv.Perm (Fin 3))
  let w : 𝟙_ (CrossedSetRel (Equiv.Perm (Fin 3))) ⟶ X ⊗ X := pairCopairing
  let m := (((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫ (α_ (X ⊗ X) X X).hom) ≫
    (pairMul ⊗ₘ pairMul)
  have h₁ := (braidingShape_rel ((λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ pairMul)
    ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ pairMul ▷ X) pairAntipode m
    ((β_ X X).hom ≫ m) pairMul (((1 : Equiv.Perm (Fin 3)), s), s, t)
    ((s, t), (1 : Equiv.Perm (Fin 3)), u)).2
    ⟨((u, (1 : Equiv.Perm (Fin 3))), (1 : Equiv.Perm (Fin 3)), s * t),
      ((s, t), (1 : Equiv.Perm (Fin 3)), s),
      ((s, t), (1 : Equiv.Perm (Fin 3)), s * t),
      (u, (1 : Equiv.Perm (Fin 3))), ((1 : Equiv.Perm (Fin 3)), s),
      (pairLeftCoaction_rel _ _).2 (by decide), (pairRightCoaction_rel _ _).2 (by decide),
      ⟨(((1 : Equiv.Perm (Fin 3)), t), s, t), (pairMonodromy_rel _ _).2 (by decide),
        ((s, t), (1 : Equiv.Perm (Fin 3)), t), by simp [s, t]; decide,
        (pairMonodromy_rel _ _).2 (by decide)⟩,
      (pairAntipode_rel _ _).2 (by decide), (pairAntipode_rel _ _).2 (by decide),
      (pairMul_rel _ _).2 (by decide), (pairMul_rel _ _).2 (by decide)⟩
  have h₂ := (congrArg (fun r => Hom.rel r (((1 : Equiv.Perm (Fin 3)), s), s, t)
    ((s, t), (1 : Equiv.Perm (Fin 3)), u)) e).mp h₁
  simp [s, t, u, smul_pairs] at h₂
  revert h₂
  decide

end CategoryTheory.CrossedSetRel
