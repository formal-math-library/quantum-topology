/-
Families of fixed points with homotopic underlying families are homotopic.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyFixedPoint
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FibreRebase
import Canon.Lemmas.FusionFieldTheory.FixedPoints.LiftOver
import Canon.Lemmas.FusionFieldTheory.FixedPoints.MapFibration
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# Families of fixed points are determined by their points

Let a simplicial group with connected points act along the fibres of a fibration which lifts
against the boundaries of dimension at least three. Two families of fixed points, constant in the
base along the universal space, are homotopic as soon as their underlying families are: the
restriction of families along a homotopy to its two ends lifts against the boundaries of
dimension at least two, and the map of fixed points it gives is a fibration, so fixed points
among the families on the ends extend. The homotopy lies over the values of the homotopy of the
underlying families.

## Main definitions and results

* `FusionFieldTheory.Colour.IsFamilyOver`: families of fixed points over given values.
* `FusionFieldTheory.Colour.restrictSections`: restriction of families to a subcomplex.
* `FusionFieldTheory.Colour.familyPoint`: a family of fixed points as a fixed point of families.
* `FusionFieldTheory.Colour.exists_homotopy_of_forget`: **homotopic underlying families.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Colour

universe u

variable {G K E B : SSet.{u}} [GrpObj G] [ModObj G E] (p : E ⟶ B)
  (hp : ∀ (c : SimplexCategoryᵒᵖ) (g : G.obj c) (z : E.obj c),
    p.app c (smulApp G E g z) = p.app c z)

/-- Restriction of families to a subcomplex of the exponent. -/
def restrictSections (φ : K ⟶ B) (S : K.Subcomplex) :
    (familySections p φ : SSet.{u}) ⟶ (familySections p (S.ι ≫ φ) : SSet.{u}) where
  app n := ↾fun a =>
    ⟨{ app := fun c b => ↾fun x => a.1.app c b x.1
       naturality := fun {c d} θ b => by
        ext x
        exact ihom_app_map a.1 b θ x.1 },
      fun c b x => a.2 c b x.1⟩
  naturality _ _ _ := rfl

/-- Restriction lifts against an inclusion when the union product lifts against the fibration. -/
theorem hasLiftingProperty_restrictSections (φ : K ⟶ B) (S : K.Subcomplex) {Y : SSet.{u}}
    (T : Y.Subcomplex) (h : HasLiftingProperty (S.unionProd T).ι p) :
    HasLiftingProperty T.ι (restrictSections p φ S) := by
  refine ⟨fun {F g₀} sq => ?_⟩
  let τ : (S : SSet.{u}) ⊗ Y ⟶ E :=
    { app := fun c => ↾fun z => (g₀.app c z.2).1.app c (𝟙 c) z.1
      naturality := fun c d θ => by
        ext z
        refine Eq.trans ?_ (ihom_app_map_id (g₀.app c z.2).1 θ z.1)
        have e : (g₀.app d (Y.map θ z.2)).1 =
            ((ihom (S : SSet.{u})).obj E).map θ (g₀.app c z.2).1 :=
          congrArg Subtype.val (NatTrans.naturality_apply g₀ θ z.2)
        refine (congrArg (fun a : ((ihom (S : SSet.{u})).obj E).obj d =>
          a.app d (𝟙 d) ((S : SSet.{u}).map θ z.1)) e).trans ?_
        exact congrArg (fun b => (g₀.app c z.2).1.app d b _) (Category.comp_id θ) }
  obtain ⟨g, hg, hgS⟩ := exists_familySections_extension φ S T h F τ
    (by
      ext c z
      exact (g₀.app c z.2).2 c (𝟙 c) z.1)
    (fun c x z => congrArg
      (fun a : (familySections p (S.ι ≫ φ) : SSet.{u}).obj c => a.1.app c (𝟙 c) x)
      (congrArg (fun t => t.app c z) sq.w).symm)
  refine CommSq.HasLift.mk' { l := g, fac_left := hg, fac_right := ?_ }
  ext c z
  refine Subtype.ext (Functor.HomObj.ext (funext fun c' => funext fun b => ?_))
  ext x
  refine (hgS c c' b x z).trans ?_
  have e : (g₀.app c' (Y.map b z)).1 = ((ihom (S : SSet.{u})).obj E).map b (g₀.app c z).1 :=
    congrArg Subtype.val (NatTrans.naturality_apply g₀ b z)
  exact (congrArg (fun a : ((ihom (S : SSet.{u})).obj E).obj c' => a.app c' (𝟙 c') x) e).trans
    (congrArg (fun b' => (g₀.app c z).1.app c' b' x) (Category.comp_id b))

/-- Restriction is equivariant. -/
theorem isModHom_restrictSections (φ : K ⟶ B) (S : K.Subcomplex) :
    letI := familySectionsModObj φ hp
    letI := familySectionsModObj (S.ι ≫ φ) hp
    IsModHom G (restrictSections p φ S) :=
  letI := familySectionsModObj φ hp
  letI := familySectionsModObj (S.ι ≫ φ) hp
  (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl

/-- Restriction along a fibration is a fibration. -/
theorem fibration_restrictSections [Fibration p] (φ : K ⟶ B) (S : K.Subcomplex) :
    Fibration (restrictSections p φ S) := by
  rw [fibration_iff]
  intro A B' j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact hasLiftingProperty_restrictSections p φ S Λ[n + 1, i]
    ((SSet.anodyneExtensions_unionProd_ι S Λ[n + 1, i] (SSet.anodyneExtensions.horn_ι i)) p
      ((fibration_iff _).1 inferInstance))

/-- The values of a family of fixed points lie over the values `φ`, whatever the point of the
universal space. -/
def IsFamilyOver (φ : K ⟶ B) (H : K ⟶ homotopyFixedPoints G E) : Prop :=
  ∀ (n : SimplexCategoryᵒᵖ) (a : K.obj n) (c : SimplexCategoryᵒᵖ) (b : n ⟶ c)
    (e : (homotopyFixedPoints.universalSpace G).obj c),
    p.app c ((H.app n a).1.app c b e) = φ.app c (K.map b a)

/-- A family of fixed points over the values `φ` is a fixed point of the families. -/
def familyPoint (φ : K ⟶ B) (H : K ⟶ homotopyFixedPoints G E) (hH : IsFamilyOver p φ H) :
    letI := familySectionsModObj φ hp
    (homotopyFixedPoints G (familySections p φ : SSet.{u})) _⦋0⦌ :=
  letI := familySectionsModObj φ hp
  ⟨{ app := fun c _ => ↾fun e => ⟨
      { app := fun d b => ↾fun x =>
          (H.app d x).1.app d (𝟙 d) ((homotopyFixedPoints.universalSpace G).map b e)
        naturality := fun {d d'} θ b => by
          ext x
          refine Eq.trans ?_ (ihom_app_map_id (H.app d x).1 θ _)
          refine Eq.trans ?_ (congrArg (fun b' => (H.app d x).1.app d' b' _) (Category.comp_id θ))
          exact congrArg₂ (fun (a : (homotopyFixedPoints G E).obj d')
              (y : (homotopyFixedPoints.universalSpace G).obj d') => a.1.app d' (𝟙 d') y)
            (NatTrans.naturality_apply H θ x)
            (Functor.map_comp_apply (homotopyFixedPoints.universalSpace G) b θ e) },
      fun d b x => (hH d x d (𝟙 d) _).trans (congrArg (φ.app d) (Functor.map_id_apply K d x))⟩
     naturality := fun {c d} θ b => by
      ext e
      refine Subtype.ext (Functor.HomObj.ext (funext fun d' => funext fun b' => ?_))
      ext x
      exact congrArg ((H.app d' x).1.app d' (𝟙 d'))
        (Functor.map_comp_apply (homotopyFixedPoints.universalSpace G) θ b' e).symm },
    fun c _ g e => Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b => by
      ext x
      exact (congrArg ((H.app d x).1.app d (𝟙 d))
        (map_smulApp G (homotopyFixedPoints.universalSpace G) b g e)).trans
        ((H.app d x).2 d (𝟙 d) (G.map b g) _)))⟩

/-- Its fixed points are the given ones. -/
theorem lift_familyPoint_fixedFamilies (φ : K ⟶ B) (H : K ⟶ homotopyFixedPoints G E)
    (hH : IsFamilyOver p φ H) :
    letI := familySectionsModObj φ hp
    lift (𝟙 K) (SSet.const (familyPoint p hp φ H hH)) ≫ fixedFamilies φ hp = H := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  refine (congrArg₂ (fun (q : (homotopyFixedPoints G E).obj c)
      (y : (homotopyFixedPoints.universalSpace G).obj c) => q.1.app c (𝟙 c) y)
    (NatTrans.naturality_apply H b a)
    (Functor.map_id_apply (homotopyFixedPoints.universalSpace G) c e)).trans ?_
  exact congrArg (fun b' => (H.app n a).1.app c b' e) (Category.comp_id b)

include hp in
/-- **Homotopic underlying families.** Two families of fixed points which are constant in the
base along the universal space and whose underlying families are homotopic are homotopic, if the
points of the group are connected and the fibration lifts against the boundaries of dimension at
least three. -/
theorem exists_homotopy_of_forget [Fibration p]
    (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (hfill : LiftsFrom p 3) {w₀ w₁ : K ⟶ E} (w : SSet.Homotopy w₀ w₁)
    (H₀ H₁ : K ⟶ homotopyFixedPoints G E)
    (hw₀ : H₀ ≫ homotopyFixedPoints.forget G E = w₀)
    (hw₁ : H₁ ≫ homotopyFixedPoints.forget G E = w₁)
    (h₀ : IsFamilyOver p (w₀ ≫ p) H₀) (h₁ : IsFamilyOver p (w₁ ≫ p) H₁) :
    ∃ W : SSet.Homotopy H₀ H₁, IsFamilyOver p (w.h ≫ p) W.h := by
  let L : SSet.{u} := K ⊗ Δ[1]
  let φ : L ⟶ B := w.h ≫ p
  let S : L.Subcomplex := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).preimage (snd K Δ[1])
  let HS : (S : SSet.{u}) ⟶ homotopyFixedPoints G E :=
    lift (SSet.Subcomplex.fromPreimage _ _) (S.ι ≫ fst K Δ[1]) ≫ boundaryOneTensorDesc H₀ H₁
  -- every simplex on the ends is one of `H₀` or of `H₁`
  let ι : Fin 2 → (K ⟶ L) := ![SSet.ι₀, SSet.ι₁]
  let H : Fin 2 → (K ⟶ homotopyFixedPoints G E) := ![H₀, H₁]
  have hι : ∀ (i : Fin 2) (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      (ι i).app c x = (x, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) :
        K ⟶ (Δ[1] : SSet.{u})).app c x) := fun i c x => by fin_cases i <;> rfl
  have hmem : ∀ (i : Fin 2) (c : SimplexCategoryᵒᵖ) (x : K.obj c),
      (ι i).app c x ∈ S.obj c := fun i c x => by
    rw [hι]
    intro hs
    obtain ⟨a, ha⟩ := hs (i + 1)
    exact absurd (ha.symm.trans (asOrderHom_const_app i c x a)) (by fin_cases i <;> decide)
  let j : Fin 2 → (K ⟶ (S : SSet.{u})) := fun i =>
    SSet.Subcomplex.lift (ι i) (by rintro c _ ⟨x, rfl⟩; exact hmem i c x)
  have hj : ∀ i, j i ≫ HS = H i := fun i => by
    ext c x
    change (if SSet.stdSimplex.asOrderHom ((ι i).app c x).2 0 = 0 then H₀.app c ((ι i).app c x).1
      else H₁.app c ((ι i).app c x).1) = _
    rw [hι, asOrderHom_const_app]
    fin_cases i <;> rfl
  have hS : ∀ (c : SimplexCategoryᵒᵖ) (z : (S : SSet.{u}).obj c),
      ∃ i, z = (j i).app c z.1.1 := fun c z => by
    refine ⟨SSet.stdSimplex.asOrderHom z.1.2 0, Subtype.ext (Eq.trans ?_ (hι _ c _).symm)⟩
    refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun a => ?_)
    exact boundaryOne_asOrderHom_eq (n := c) ⟨z.1.2, z.2⟩ a 0
  have hval : IsFamilyOver p (S.ι ≫ φ) HS := by
    intro n z c b e
    obtain ⟨i, hi⟩ := hS n z
    rw [hi, ← NatTrans.comp_app_apply (j i) HS, hj, ← NatTrans.naturality_apply (j i)]
    fin_cases i
    · exact (h₀ n _ c b e).trans (congrArg (p.app c)
        (congrArg (fun t : K ⟶ E => t.app c (K.map b z.1.1)) w.h₀).symm)
    · exact (h₁ n _ c b e).trans (congrArg (p.app c)
        (congrArg (fun t : K ⟶ E => t.app c (K.map b z.1.1)) w.h₁).symm)
  let _ := familySectionsModObj φ hp
  let _ := familySectionsModObj (S.ι ≫ φ) hp
  have := fibration_restrictSections p φ S
  have := isModHom_restrictSections p hp φ S
  let y : (familySections p φ : SSet.{u}) _⦋0⦌ :=
    ⟨Functor.HomObj.ofNatTrans w.h, fun _ _ _ => rfl⟩
  have hL : ∀ (n : ℕ) (x : L.nonDegenerate n), x.1 ∉ S.obj _ → 1 ≤ n := fun n x hx => by
    rcases n with _ | n
    · refine absurd ?_ hx
      change x.1.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj _
      rw [SSet.boundary_obj_eq_univ 0 1 (by omega)]
      exact Set.mem_univ _
    · omega
  obtain ⟨h, -, hh⟩ := exists_fixedPoint_lift_over (restrictSections p φ S) hG
    (fun m hm => hasLiftingProperty_restrictSections p φ S ∂Δ[m]
      ((hasLiftingProperty_unionProd_iff _ _ p).2 (hfill.restrictFib S 1 hL m (by omega))))
    y (familyPoint p hp (S.ι ≫ φ) HS hval) (by
      rw [homotopyFixedPoints.forget_app_apply]
      refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext z
      obtain ⟨i, hi⟩ := hS c z
      change (HS.app c z).1.app c (𝟙 c) (fun _ => _) = w.h.app c z.1
      rw [hi, ← NatTrans.comp_app_apply (j i) HS, hj]
      refine (congrArg (((H i).app c z.1.1).1.app c (𝟙 c))
        (funext fun _ => map_oneApp G b :
          (fun _ => G.map b (oneApp G _)) = fun _ : Fin (c.unop.len + 1) => oneApp G c)).trans ?_
      rw [← homotopyFixedPoints.forget_app_apply]
      fin_cases i
      · exact (congrArg (fun t => t.app c z.1.1) hw₀).trans
          (congrArg (fun t => t.app c z.1.1) w.h₀).symm
      · exact (congrArg (fun t => t.app c z.1.1) hw₁).trans
          (congrArg (fun t => t.app c z.1.1) w.h₁).symm)
  have := fibration_mapFixedPoints (G := G) (restrictSections p φ S)
  obtain ⟨h', hh', -⟩ := exists_π₀_mk_eq_of_fibration (mapFixedPoints (restrictSections p φ S)) h hh
  let Γ : L ⟶ homotopyFixedPoints G E := lift (𝟙 L) (SSet.const h') ≫ fixedFamilies φ hp
  have hΓ : ∀ i, ι i ≫ Γ = H i := fun i => by
    rw [← hj i, ← lift_familyPoint_fixedFamilies p hp (S.ι ≫ φ) HS hval, ← hh']
    rfl
  refine ⟨{ h := Γ, h₀ := hΓ 0, h₁ := hΓ 1, rel := ?_ }, fun n z c b e => ?_⟩
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx
  · exact fixedFamilies_value φ hp n z _ c b e

end FusionFieldTheory.Colour
