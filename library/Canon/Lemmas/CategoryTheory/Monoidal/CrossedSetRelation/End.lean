/-
The end of the ribbon category of relations between crossed sets of a group.
-/
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedSetRelation
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin

/-!
# The end of the relations between crossed sets

Among relations between crossed sets of `G` the end of `X ⊗ X*` is the set of pairs `(h, g)` under
simultaneous conjugation, of degree `g h g⁻¹ h⁻¹`, projected to the pairs `(g y, y)` with
`|y| = h`.  Its structure morphisms are the product of the second entries, the antipode
`(h, g) ↦ (g h⁻¹ g⁻¹, g h g⁻¹ h⁻¹ g⁻¹)` and the ribbon `(h, g) ↦ (h, g h)`.

* `CategoryTheory.CrossedSetRel.pairGraph_universal`: the pairs are the end.
* `CategoryTheory.CrossedSetRel.pairMul_π` and its companions: the equations of the structure.
* `CategoryTheory.CrossedSetRel.not_antipode_twist` and its companions: the conventions with the
  twist, the inverse braiding or the inverse twist in the wrong place fail for the symmetric group
  on three letters.
* `CategoryTheory.CrossedSetRel.pairEnd_hopf`: the end is a Hopf algebra.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.CrossedSetRel

variable {G : Type} [Group G]

/-- The pairs `(h, g)` under simultaneous conjugation. -/
abbrev pairs (G : Type) [Group G] : CrossedSetRel G :=
  { carrier := G × G
    action :=
      { smul := fun k p => (k * p.1 * k⁻¹, k * p.2 * k⁻¹)
        one_smul := fun p => show (1 * p.1 * 1⁻¹, 1 * p.2 * 1⁻¹) = p by simp
        mul_smul := fun k l p => show (k * l * p.1 * (k * l)⁻¹, k * l * p.2 * (k * l)⁻¹) =
          (k * (l * p.1 * l⁻¹) * k⁻¹, k * (l * p.2 * l⁻¹) * k⁻¹) by
            refine Prod.ext ?_ ?_ <;> dsimp only <;> group }
    deg := fun p => p.2 * p.1 * p.2⁻¹ * p.1⁻¹
    deg_smul := fun k p => show k * p.2 * k⁻¹ * (k * p.1 * k⁻¹) * (k * p.2 * k⁻¹)⁻¹ *
      (k * p.1 * k⁻¹)⁻¹ = k * (p.2 * p.1 * p.2⁻¹ * p.1⁻¹) * k⁻¹ by group }

/-- The pairs `(g y, y)` with `|y| = h`: the projection to `X ⊗ X*`. -/
def pairGraph (X : CrossedSetRel G) : pairs G ⟶ X ⊗ Xᘁ :=
  ⟨fun (p : G × G) (q : X.carrier × X.carrier) => X.deg q.2 = p.1 ∧ q.1 = p.2 • q.2,
    fun k (p : G × G) (q : X.carrier × X.carrier) ⟨e, e'⟩ =>
      show X.deg (k • q.2) = k * p.1 * k⁻¹ ∧ k • q.1 = (k * p.2 * k⁻¹) • k • q.2 from
        ⟨by rw [X.deg_smul, e], by rw [e', smul_smul, smul_smul]; congr 1; group⟩,
    fun (p : G × G) (q : X.carrier × X.carrier) ⟨e, e'⟩ =>
      show X.deg q.1 * (X.deg q.2)⁻¹ = p.2 * p.1 * p.2⁻¹ * p.1⁻¹ by
        rw [e', X.deg_smul, e]⟩

@[simp]
theorem pairGraph_rel (X : CrossedSetRel G) (p : G × G) (q : X.carrier × X.carrier) :
    (pairGraph X).rel p q ↔ X.deg q.2 = p.1 ∧ q.1 = p.2 • q.2 :=
  Iff.rfl

@[simp]
theorem exists_pairs {P : (pairs G).carrier → Prop} : (∃ p, P p) ↔ ∃ h g : G, P (h, g) :=
  ⟨fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩, fun ⟨a, b, h⟩ => ⟨(a, b), h⟩⟩

/-- The projection at the translations reads off a pair. -/
theorem pairGraph_translations (a b h g : G) :
    (pairGraph (translations a)).rel (h, g) (b, (1 : G)) ↔ h = a ∧ g = b := by
  simp [eq_comm]

theorem pairGraph_dinatural {X Y : CrossedSetRel G} (f : X ⟶ Y) :
    pairGraph X ≫ f ▷ Xᘁ = pairGraph Y ≫ Y ◁ fᘁ := by
  ext ⟨h, g⟩ ⟨y, x⟩
  simp
  constructor
  · rintro ⟨e, hf⟩
    have hf' : f.rel x (g⁻¹ • y) := by simpa using f.invariant g⁻¹ _ _ hf
    exact ⟨g⁻¹ • y, by rw [f.deg_eq _ _ hf', e], by simp, hf'⟩
  · rintro ⟨b, e, rfl, hf⟩
    exact ⟨by rw [← f.deg_eq _ _ hf, e], f.invariant _ _ _ hf⟩

theorem wedge_determined {M : CrossedSetRel G} (g : ∀ X : CrossedSetRel G, M ⟶ X ⊗ Xᘁ)
    (hg : ∀ {X Y : CrossedSetRel G} (f : X ⟶ Y), g X ≫ f ▷ Xᘁ = g Y ≫ Y ◁ fᘁ)
    (m : M.carrier) (X : CrossedSetRel G) (x y : X.carrier) :
    (g X).rel m (x, y) ↔
      ∃ k : G, (g (translations (X.deg y))).rel m (k, (1 : G)) ∧ x = k • y := by
  have e := congrArg (fun r : M ⟶ X ⊗ (translations (X.deg y))ᘁ => r.rel m (x, (1 : G)))
    (hg (X := translations (X.deg y)) (Y := X)
      (graph (fun k : G => k • y) (fun a k => mul_smul a k y) fun k => X.deg_smul k y))
  simp [graph] at e
  exact e.symm

theorem pairGraph_universal (M : CrossedSetRel G) (g : ∀ X : CrossedSetRel G, M ⟶ X ⊗ Xᘁ)
    (hg : ∀ {X Y : CrossedSetRel G} (f : X ⟶ Y), g X ≫ f ▷ Xᘁ = g Y ≫ Y ◁ fᘁ) :
    ∃! h : M ⟶ pairs G, ∀ X, h ≫ pairGraph X = g X := by
  refine ⟨⟨fun m (p : G × G) => (g (translations p.1)).rel m (p.2, (1 : G)),
    fun a m (p : G × G) e => ?_, fun m (p : G × G) e => ?_⟩, fun X => ?_, fun r hr => ?_⟩
  · have e' := (g (translations p.1)).invariant a _ _ e
    rw [show a • ((p.2, (1 : G)) : (translations p.1 ⊗ (translations p.1)ᘁ).carrier) =
      ((a * p.2, a) : G × G) by exact Prod.ext rfl (mul_one a)] at e'
    obtain ⟨k, hk, hk'⟩ :=
      (wedge_determined g hg (a • m) (translations p.1) (a * p.2 : G) a).1 e'
    rw [show k = a * p.2 * a⁻¹ by rw [show (a * p.2 : G) = k * a from hk']; group] at hk
    exact hk
  · have e' := (g (translations p.1)).deg_eq _ _ e
    simpa using e'
  · ext m ⟨x, y⟩
    rw [wedge_determined g hg]
    simp
  · ext m ⟨a, b⟩
    have e := congrArg (fun s : M ⟶ translations a ⊗ (translations a)ᘁ => s.rel m (b, (1 : G)))
      (hr (translations a))
    simp at e
    exact e

/-- Pairs that meet multiply in the second entries. -/
def pairMul : pairs G ⊗ pairs G ⟶ pairs G :=
  ⟨fun (q : (G × G) × G × G) (r : G × G) =>
      q.1.1 = q.2.2 * q.2.1 * q.2.2⁻¹ ∧ r.1 = q.2.1 ∧ r.2 = q.1.2 * q.2.2,
    fun k (q : (G × G) × G × G) (r : G × G) ⟨e, e', e''⟩ =>
      show k * q.1.1 * k⁻¹ = k * q.2.2 * k⁻¹ * (k * q.2.1 * k⁻¹) * (k * q.2.2 * k⁻¹)⁻¹ ∧
        k * r.1 * k⁻¹ = k * q.2.1 * k⁻¹ ∧
          k * r.2 * k⁻¹ = k * q.1.2 * k⁻¹ * (k * q.2.2 * k⁻¹) by
        rw [e, e', e'']; refine ⟨?_, rfl, ?_⟩ <;> group,
    fun (q : (G × G) × G × G) (r : G × G) ⟨e, e', e''⟩ =>
      show r.2 * r.1 * r.2⁻¹ * r.1⁻¹ = q.1.2 * q.1.1 * q.1.2⁻¹ * q.1.1⁻¹ *
        (q.2.2 * q.2.1 * q.2.2⁻¹ * q.2.1⁻¹) by rw [e, e', e'']; group⟩

@[simp]
theorem pairMul_rel (q : (G × G) × G × G) (r : G × G) :
    (pairMul (G := G)).rel q r ↔
      q.1.1 = q.2.2 * q.2.1 * q.2.2⁻¹ ∧ r.1 = q.2.1 ∧ r.2 = q.1.2 * q.2.2 :=
  Iff.rfl

/-- The pairs with neutral second entry. -/
def pairOne : 𝟙_ (CrossedSetRel G) ⟶ pairs G :=
  ⟨fun _ (r : G × G) => r.2 = 1,
    fun k _ (r : G × G) e => show k * r.2 * k⁻¹ = 1 by rw [e]; group,
    fun _ (r : G × G) e => show r.2 * r.1 * r.2⁻¹ * r.1⁻¹ = 1 by rw [e]; group⟩

@[simp]
theorem pairOne_rel (u : PUnit) (r : G × G) : (pairOne (G := G)).rel u r ↔ r.2 = 1 :=
  Iff.rfl

/-- The pairs with neutral first entry. -/
def pairCounit : pairs G ⟶ 𝟙_ (CrossedSetRel G) :=
  ⟨fun (r : G × G) _ => r.1 = 1,
    fun k (r : G × G) _ e => show k * r.1 * k⁻¹ = 1 by rw [e]; group,
    fun (r : G × G) _ e => show 1 = r.2 * r.1 * r.2⁻¹ * r.1⁻¹ by rw [e]; group⟩

@[simp]
theorem pairCounit_rel (r : G × G) (u : PUnit) : (pairCounit (G := G)).rel r u ↔ r.1 = 1 :=
  Iff.rfl

/-- The commutator of the second entry with the first. -/
def commutator (h g : G) : G := g * h * g⁻¹ * h⁻¹

/-- The coproduct: the first entry is divided into two degrees. -/
def pairComul : pairs G ⟶ pairs G ⊗ pairs G :=
  ⟨fun (p : G × G) (q : (G × G) × G × G) =>
      q.2.2 = p.2 ∧ q.1.2 = p.2 * (commutator q.2.1 p.2)⁻¹ ∧
        q.1.1 = commutator q.2.1 p.2 * (p.1 * q.2.1⁻¹) * (commutator q.2.1 p.2)⁻¹,
    fun k (p : G × G) (q : (G × G) × G × G) ⟨e, e', e''⟩ =>
      show k * q.2.2 * k⁻¹ = k * p.2 * k⁻¹ ∧
        k * q.1.2 * k⁻¹ = k * p.2 * k⁻¹ * (commutator (k * q.2.1 * k⁻¹) (k * p.2 * k⁻¹))⁻¹ ∧
        k * q.1.1 * k⁻¹ = commutator (k * q.2.1 * k⁻¹) (k * p.2 * k⁻¹) *
          (k * p.1 * k⁻¹ * (k * q.2.1 * k⁻¹)⁻¹) *
            (commutator (k * q.2.1 * k⁻¹) (k * p.2 * k⁻¹))⁻¹ by
        rw [e, e', e'', commutator, commutator]; refine ⟨rfl, ?_, ?_⟩ <;> group,
    fun (p : G × G) (q : (G × G) × G × G) ⟨e, e', e''⟩ =>
      show q.1.2 * q.1.1 * q.1.2⁻¹ * q.1.1⁻¹ * (q.2.2 * q.2.1 * q.2.2⁻¹ * q.2.1⁻¹) =
        p.2 * p.1 * p.2⁻¹ * p.1⁻¹ by rw [e, e', e'', commutator]; group⟩

@[simp]
theorem pairComul_rel (p : G × G) (q : (G × G) × G × G) :
    (pairComul (G := G)).rel p q ↔
      q.2.2 = p.2 ∧ q.1.2 = p.2 * (commutator q.2.1 p.2)⁻¹ ∧
        q.1.1 = commutator q.2.1 p.2 * (p.1 * q.2.1⁻¹) * (commutator q.2.1 p.2)⁻¹ :=
  Iff.rfl

/-- The antipode. -/
def pairAntipode : pairs G ⟶ pairs G :=
  ⟨fun (p : G × G) (r : G × G) =>
      r.1 = p.2 * p.1⁻¹ * p.2⁻¹ ∧ r.2 = commutator p.1 p.2 * p.2⁻¹,
    fun k (p : G × G) (r : G × G) ⟨e, e'⟩ =>
      show k * r.1 * k⁻¹ = k * p.2 * k⁻¹ * (k * p.1 * k⁻¹)⁻¹ * (k * p.2 * k⁻¹)⁻¹ ∧
        k * r.2 * k⁻¹ = commutator (k * p.1 * k⁻¹) (k * p.2 * k⁻¹) * (k * p.2 * k⁻¹)⁻¹ by
        rw [e, e', commutator, commutator]; refine ⟨?_, ?_⟩ <;> group,
    fun (p : G × G) (r : G × G) ⟨e, e'⟩ =>
      show r.2 * r.1 * r.2⁻¹ * r.1⁻¹ = p.2 * p.1 * p.2⁻¹ * p.1⁻¹ by
        rw [e, e', commutator]; group⟩

@[simp]
theorem pairAntipode_rel (p r : G × G) :
    (pairAntipode (G := G)).rel p r ↔
      r.1 = p.2 * p.1⁻¹ * p.2⁻¹ ∧ r.2 = commutator p.1 p.2 * p.2⁻¹ :=
  Iff.rfl

/-- The ribbon morphism. -/
def pairRibbon : pairs G ≅ pairs G :=
  isoOfEquiv
    { toFun := fun p => (p.1, p.2 * p.1)
      invFun := fun p => (p.1, p.2 * p.1⁻¹)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
    (fun k p => show (k * p.1 * k⁻¹, k * p.2 * k⁻¹ * (k * p.1 * k⁻¹)) =
      (k * p.1 * k⁻¹, k * (p.2 * p.1) * k⁻¹) from Prod.ext rfl (by group))
    fun p => show p.2 * p.1 * p.1 * (p.2 * p.1)⁻¹ * p.1⁻¹ = p.2 * p.1 * p.2⁻¹ * p.1⁻¹ by group

@[simp]
theorem pairRibbon_hom_rel (p r : G × G) :
    (pairRibbon (G := G)).hom.rel p r ↔ r = (p.1, p.2 * p.1) :=
  Iff.rfl

@[simp]
theorem pairRibbon_inv_rel (p r : G × G) :
    (pairRibbon (G := G)).inv.rel p r ↔ r = (p.1, p.2 * p.1⁻¹) :=
  Iff.rfl

/-- The form at the pairs with neutral second entry. -/
def pairForm : pairs G ⟶ 𝟙_ (CrossedSetRel G) :=
  ⟨fun (r : G × G) _ => r.2 = 1,
    fun k (r : G × G) _ e => show k * r.2 * k⁻¹ = 1 by rw [e]; group,
    fun (r : G × G) _ e => show 1 = r.2 * r.1 * r.2⁻¹ * r.1⁻¹ by rw [e]; group⟩

@[simp]
theorem pairForm_rel (r : G × G) (u : PUnit) : (pairForm (G := G)).rel r u ↔ r.2 = 1 :=
  Iff.rfl

/-- The element of the pairs with neutral first entry. -/
def pairElement : 𝟙_ (CrossedSetRel G) ⟶ pairs G :=
  ⟨fun _ (r : G × G) => r.1 = 1,
    fun k _ (r : G × G) e => show k * r.1 * k⁻¹ = 1 by rw [e]; group,
    fun _ (r : G × G) e => show r.2 * r.1 * r.2⁻¹ * r.1⁻¹ = 1 by rw [e]; group⟩

@[simp]
theorem pairElement_rel (u : PUnit) (r : G × G) : (pairElement (G := G)).rel u r ↔ r.1 = 1 :=
  Iff.rfl

theorem pairMul_π (X : CrossedSetRel G) : pairMul ≫ pairGraph X =
    (pairGraph X ⊗ₘ pairGraph X) ≫ (α_ X Xᘁ (X ⊗ Xᘁ)).hom ≫ X ◁ (α_ Xᘁ X Xᘁ).inv ≫
      X ◁ (ε_ X Xᘁ ▷ Xᘁ) ≫ X ◁ (λ_ Xᘁ).hom := by
  ext ⟨⟨a, b⟩, a', b'⟩ ⟨x, z⟩
  simp
  constructor
  · rintro ⟨e, e', rfl⟩
    exact ⟨⟨by rw [X.deg_smul, e', e], mul_smul b b' z⟩, e'⟩
  · rintro ⟨⟨e, rfl⟩, e'⟩
    exact ⟨by rw [← e, X.deg_smul, e'], e', (mul_smul b b' z).symm⟩

theorem pairOne_π (X : CrossedSetRel G) : pairOne ≫ pairGraph X = η_ X Xᘁ := by
  ext ⟨⟩ ⟨x, y⟩
  simp [eq_comm]

theorem pairCounit_π : pairGraph (G := G) (𝟙_ (CrossedSetRel G)) = pairCounit ≫
    (RightRigidCategory.rightDual (𝟙_ (CrossedSetRel G))).exact.coevaluation := by
  ext ⟨a, b⟩ ⟨⟨⟩, ⟨⟩⟩
  simp
  exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, rfl⟩⟩

theorem pairComul_π (X Y : CrossedSetRel G) : pairComul ≫ (pairGraph X ⊗ₘ pairGraph Y) =
    pairGraph (X ⊗ Y) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫
      (α_ X Y (Yᘁ ⊗ Xᘁ)).hom ≫ X ◁ (α_ Y Yᘁ Xᘁ).inv ≫ X ◁ (β_ (Y ⊗ Yᘁ) Xᘁ).hom ≫
      (α_ X Xᘁ (Y ⊗ Yᘁ)).inv := by
  ext ⟨h, g⟩ ⟨⟨x, x'⟩, y, y'⟩
  simp [commutator, mul_smul]
  constructor
  · rintro ⟨⟨e₁, e₂⟩, rfl⟩
    refine ⟨(Y.deg y' • (Y.deg (g • y'))⁻¹ • x', y'), ?_, ⟨?_, ?_⟩, rfl, rfl⟩
    · simp only [X.deg_smul, Y.deg_smul, e₁]; group
    · simp only [e₂, Y.deg_smul, smul_smul]; congr 1; group
    · simp [smul_smul]
  · rintro ⟨⟨b₁, b₂⟩, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
    simp only [X.deg_smul, Y.deg_smul, smul_smul, and_true]
    refine ⟨?_, ?_⟩
    · group
    · congr 1; group

theorem pairAntipode_π (X : CrossedSetRel G) :
    pairAntipode ≫ pairGraph X ≫ (BalancedCategory.twist X).inv ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫
      Xᘁ ◁ RibbonCategory.canonicalPivotal X = pairGraph Xᘁ := by
  ext ⟨h, g⟩ ⟨a, z⟩
  simp [commutator]
  have key : X.deg a = g * h⁻¹ * g⁻¹ →
      (X.deg (X.deg a • (g * h * g⁻¹ * h⁻¹ * g⁻¹) • a))⁻¹ • X.deg a •
        (g * h * g⁻¹ * h⁻¹ * g⁻¹) • a = g⁻¹ • a := fun e => by
    rw [X.deg_smul, X.deg_smul, e, smul_smul, smul_smul]; congr 1; group
  constructor
  · rintro ⟨e, rfl⟩
    rw [key e, X.deg_smul, e]
    exact ⟨by group, (smul_inv_smul g a).symm⟩
  · rintro ⟨e, rfl⟩
    have e' : X.deg (g • z) = g * h⁻¹ * g⁻¹ := by rw [← e, inv_inv, X.deg_smul]
    exact ⟨e', ((key e').trans (inv_smul_smul g z)).symm⟩

theorem pairRibbon_π (X : CrossedSetRel G) :
    pairRibbon.hom ≫ pairGraph X = pairGraph X ≫ (BalancedCategory.twist X).hom ▷ Xᘁ := by
  ext ⟨h, g⟩ ⟨x, y⟩
  simp
  intro e
  rw [X.deg_smul, e, smul_smul, inv_mul_cancel_right]

/-- The projections are jointly monic. -/
theorem hom_ext_pairGraph {M : CrossedSetRel G} {r s : M ⟶ pairs G}
    (h : ∀ X, r ≫ pairGraph X = s ≫ pairGraph X) : r = s := by
  ext m ⟨a, b⟩
  have e := congrArg (fun t : M ⟶ translations a ⊗ (translations a)ᘁ => t.rel m (b, (1 : G)))
    (h (translations a))
  simp at e
  exact e

/-- The pairs of projections are jointly monic. -/
theorem hom_ext_pairGraph₂ {M : CrossedSetRel G} {r s : M ⟶ pairs G ⊗ pairs G}
    (h : ∀ X Y, r ≫ (pairGraph X ⊗ₘ pairGraph Y) = s ≫ (pairGraph X ⊗ₘ pairGraph Y)) :
    r = s := by
  ext m ⟨⟨a, b⟩, a', b'⟩
  have e := congrArg
    (fun t : M ⟶ (translations a ⊗ (translations a)ᘁ) ⊗ translations a' ⊗ (translations a')ᘁ =>
      t.rel m ((b, (1 : G)), b', (1 : G))) (h (translations a) (translations a'))
  simp at e
  exact e

/-- The end is a Hopf algebra: product and coproduct are associative, unit and counit are neutral
for them and the antipode inverts the identity on either side. -/
theorem pairEnd_hopf :
    ((pairMul (G := G)) ▷ pairs G ≫ pairMul =
        (α_ (pairs G) (pairs G) (pairs G)).hom ≫ pairs G ◁ pairMul ≫ pairMul) ∧
    ((pairComul (G := G)) ≫ pairComul ▷ pairs G ≫ (α_ (pairs G) (pairs G) (pairs G)).hom =
        pairComul ≫ pairs G ◁ pairComul) ∧
    ((λ_ (pairs G)).inv ≫ pairOne ▷ pairs G ≫ pairMul = 𝟙 (pairs G) ∧
      (ρ_ (pairs G)).inv ≫ pairs G ◁ pairOne ≫ pairMul = 𝟙 (pairs G)) ∧
    (pairComul ≫ pairCounit ▷ pairs G ≫ (λ_ (pairs G)).hom = 𝟙 (pairs G) ∧
      pairComul ≫ pairs G ◁ pairCounit ≫ (ρ_ (pairs G)).hom = 𝟙 (pairs G)) ∧
    ((pairComul (G := G)) ≫ pairAntipode ▷ pairs G ≫ pairMul = pairCounit ≫ pairOne ∧
      (pairComul (G := G)) ≫ pairs G ◁ pairAntipode ≫ pairMul = pairCounit ≫ pairOne) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext ⟨⟨⟨a, b⟩, c, d⟩, e, f⟩ ⟨r, t⟩
    simp
    constructor
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨⟨by group, rfl⟩, rfl, by group⟩
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨by group, rfl, rfl, by group⟩
  · ext ⟨h, g⟩ ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩
    simp [commutator]
    constructor
    · rintro ⟨a₁, a₂, ⟨ha, hb⟩, hp⟩
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ :
          (c = a₂ ∧ d = g * (a₁ * (g * (a₁⁻¹ * g⁻¹)))) ∧ e = a₁ ∧ f = g :=
        ⟨⟨congrArg (fun p => p.1.1) hp, congrArg (fun p => p.1.2) hp⟩,
          congrArg (fun p => p.2.1) hp, congrArg (fun p => p.2.2) hp⟩
      refine ⟨e * f * e⁻¹ * f⁻¹ * c * (f * e * f⁻¹ * e⁻¹) * e, ⟨?_, ?_⟩, rfl, rfl, ?_⟩
      · rw [ha]; group
      · rw [hb]; group
      · group
    · rintro ⟨a₁, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      exact ⟨e, _, ⟨by group, by group⟩, rfl⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp [commutator]
    constructor
    · rintro ⟨rfl, e⟩
      have := congrArg (fun z => (d * c * d⁻¹ * c⁻¹)⁻¹ * z * (d * c * d⁻¹ * c⁻¹) * c) e
      group at this
      exact ⟨this, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by group⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp [commutator]
    exact And.comm
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp [commutator]
    constructor
    · rintro ⟨e, rfl⟩
      have := congrArg (fun z => (b * c)⁻¹ * z * b) e
      group at this
      have ha : a = 1 := by simpa using this
      subst ha
      exact ⟨rfl, by group⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨by group, by group⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp [commutator]
    constructor
    · rintro ⟨a₁, e, rfl, rfl⟩
      have := congrArg (fun z => (b * a₁ * b⁻¹ * a₁⁻¹)⁻¹ * z * (b * a₁ * b⁻¹ * a₁⁻¹) * a₁) e
      group at this
      have ha : a = 1 := by simpa using this
      subst ha
      exact ⟨rfl, by group⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨b⁻¹ * c⁻¹ * b, by group, by group, by group⟩

/-- The antipode fails the equation with the twist in place of its inverse. -/
theorem not_antipode_twist :
    ¬ ∀ X : CrossedSetRel (Equiv.Perm (Fin 3)),
      pairAntipode ≫ pairGraph X ≫ (BalancedCategory.twist X).hom ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫
        Xᘁ ◁ RibbonCategory.canonicalPivotal X = pairGraph Xᘁ := fun e => by
  let c : Equiv.Perm (Fin 3) := finRotate 3
  have := congrArg (fun r => Hom.rel r (c⁻¹, (1 : Equiv.Perm (Fin 3)))
    ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)))) (e (translations c))
  simp [c, commutator] at this
  revert this; decide

/-- The antipode fails the equation with the braiding in place of its inverse. -/
theorem not_antipode_braiding :
    ¬ ∀ X : CrossedSetRel (Equiv.Perm (Fin 3)),
      pairAntipode ≫ pairGraph X ≫ (BalancedCategory.twist X).inv ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫
        Xᘁ ◁ RibbonCategory.canonicalPivotal X = pairGraph Xᘁ := fun e => by
  let c : Equiv.Perm (Fin 3) := finRotate 3
  have := congrArg (fun r => Hom.rel r (c⁻¹, (1 : Equiv.Perm (Fin 3)))
    ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)))) (e (translations c))
  simp [c, commutator] at this
  obtain ⟨x, -, h₁, h₂⟩ := this
  exact (show ∀ p : Equiv.Perm (Fin 3), 1 = p * finRotate 3 →
    ¬ (1 = p * ((finRotate 3)⁻¹ * p⁻¹) * p) by decide) x h₁ h₂

/-- The antipode fails the equation without the twist. -/
theorem not_antipode_untwisted :
    ¬ ∀ X : CrossedSetRel (Equiv.Perm (Fin 3)),
      pairAntipode ≫ pairGraph X ≫ (β_ Xᘁ X).inv ≫
        Xᘁ ◁ RibbonCategory.canonicalPivotal X = pairGraph Xᘁ := fun e => by
  let c : Equiv.Perm (Fin 3) := finRotate 3
  have := congrArg (fun r => Hom.rel r (c⁻¹, (1 : Equiv.Perm (Fin 3)))
    ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)))) (e (translations c))
  simp [c, commutator] at this
  revert this; decide

/-- The coproduct fails the equation with the inverse braiding. -/
theorem not_comul_braiding_inv :
    ¬ ∀ X Y : CrossedSetRel (Equiv.Perm (Fin 3)),
      pairComul ≫ (pairGraph X ⊗ₘ pairGraph Y) = pairGraph (X ⊗ Y) ≫
        (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom ≫ (α_ X Y (Yᘁ ⊗ Xᘁ)).hom ≫
        X ◁ (α_ Y Yᘁ Xᘁ).inv ≫ X ◁ (β_ Xᘁ (Y ⊗ Yᘁ)).inv ≫ (α_ X Xᘁ (Y ⊗ Yᘁ)).inv := fun e => by
  let g : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have := congrArg (fun r => Hom.rel r (b, g)
    ((g, commutator b g), (g, (1 : Equiv.Perm (Fin 3))))) (e (translations 1) (translations b))
  simp [b, g, commutator] at this
  obtain ⟨x, -, h₁, h₂, -⟩ := this.1 (by decide)
  rw [h₁] at h₂
  exact (show ¬ (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 :
    Equiv.Perm (Fin 3)) = 1 by decide) h₂

/-- The ribbon morphism fails the equation with the inverse twist. -/
theorem not_ribbon_twist_inv :
    ¬ ∀ X : CrossedSetRel (Equiv.Perm (Fin 3)),
      pairRibbon.hom ≫ pairGraph X = pairGraph X ≫ (BalancedCategory.twist X).inv ▷ Xᘁ :=
  fun e => by
  let c : Equiv.Perm (Fin 3) := finRotate 3
  have := congrArg (fun r => Hom.rel r (c, (1 : Equiv.Perm (Fin 3)))
    (c, (1 : Equiv.Perm (Fin 3)))) (e (translations c))
  simp [c] at this
  revert this; decide

/-- The ribbon morphism is neither the identity nor its own inverse. -/
theorem pairRibbon_ne :
    (pairRibbon (G := Equiv.Perm (Fin 3))).hom ≠ 𝟙 _ ∧
      (pairRibbon (G := Equiv.Perm (Fin 3))).hom ≠ pairRibbon.inv := by
  let c : Equiv.Perm (Fin 3) := finRotate 3
  constructor <;> intro e <;>
    have := congrArg (fun r => Hom.rel r (c, (1 : Equiv.Perm (Fin 3))) (c, c)) e <;>
    simp [c] at this <;> revert this <;> decide

end CategoryTheory.CrossedSetRel
