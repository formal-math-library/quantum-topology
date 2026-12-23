import Canon.Lemmas.CobordismLow.Equivariant.FreeSource
import Canon.Lemmas.CobordismLow.Equivariant.PathAction

/-!
# Equivariant maps out of free simplicial sets are invariant in the target

For a simplicial group `G` acting freely on `P`, an equivariant weak homotopy equivalence of Kan
complexes induces a weak homotopy equivalence of the spaces of equivariant maps out of `P`.  An
equivariant trivial fibration induces one, as the orbits of the products with its ends form a
trivial fibration.  In general the map factors through its homotopy fibre product with the
identity, whose two projections are equivariant trivial fibrations.

## Main results

* `CobordismLow.equivariantPostcomp`: composition of equivariant maps with an equivariant map.
* `CobordismLow.isWeakEquivalence_equivariantPostcomp`: it is a weak homotopy equivalence.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

namespace CobordismLow

variable {G P Y Y' Y'' : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G Y] [ModObj G Y']
  [ModObj G Y'']

variable (P) in
/-- Composition of the equivariant maps out of `P` with an equivariant map of targets. -/
def equivariantPostcomp (f : Y ⟶ Y') [IsModHom G f] :
    (equivariantHom G P Y).toSSet ⟶ (equivariantHom G P Y').toSSet :=
  SSet.Subcomplex.lift ((equivariantHom G P Y).ι ≫ (ihom P).map f) (by
    rintro n _ ⟨a, rfl⟩ c b g p
    exact (congrArg (f.app c) (a.2 c b g p)).trans (app_smulApp f g (a.1.app c b p)))

/-- Composing with two maps in turn is composing with their composite. -/
theorem equivariantPostcomp_comp (f : Y ⟶ Y') (g : Y' ⟶ Y'') [IsModHom G f] [IsModHom G g]
    [IsModHom G (f ≫ g)] :
    equivariantPostcomp (G := G) P f ≫ equivariantPostcomp P g = equivariantPostcomp P (f ≫ g) := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

/-- Composing with the identity is the identity. -/
theorem equivariantPostcomp_id [IsModHom G (𝟙 Y)] :
    equivariantPostcomp (G := G) P (𝟙 Y) = 𝟙 _ := by
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  rfl

variable (P) in
/-- The map of the orbits of products given by an equivariant map of second factors. -/
def orbitProdMap (f : Y ⟶ Y') [IsModHom G f] : orbitProd G P Y ⟶ orbitProd G P Y' :=
  letI := tensorModObj G P Y
  letI := tensorModObj G P Y'
  { app := fun c => ↾Quot.map (fun x : (P ⊗ Y).obj c => (x.1, f.app c x.2))
      (fun x _ ⟨g, hg⟩ => ⟨g, Prod.ext (congrArg (fun z : (P ⊗ Y).obj c => z.1) hg)
        ((app_smulApp f g x.2).symm.trans
          (congrArg (fun z : (P ⊗ Y).obj c => f.app c z.2) hg))⟩)
    naturality := fun c d θ => by
      ext x
      induction x using Quot.ind with
      | _ x => exact congrArg (orbitPair G P Y' _) (congrArg (fun φ => φ x.2) (f.naturality θ)) }

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
  Function.Injective fun g : G.obj c => smulApp G P g p)

include hfree

/-- An equivariant map that lifts against the boundary inclusions induces one of orbits of
products. -/
theorem hasLiftingProperty_boundary_orbitProdMap (f : Y ⟶ Y') [IsModHom G f] (n : ℕ)
    [HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f] :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (orbitProdMap (G := G) P f) := by
  refine ⟨fun {u b} sq => ?_⟩
  obtain ⟨⟨p, y'⟩, hp⟩ := Quot.exists_rep (SSet.yonedaEquiv b)
  have hb : ∀ (c : SimplexCategoryᵒᵖ) (s : (Δ[n] : SSet.{u}).obj c),
      b.app c s = orbitPair G P Y' (P.map (SSet.stdSimplex.objEquiv s).op p)
        (Y'.map (SSet.stdSimplex.objEquiv s).op y') := by
    intro c s
    have h1 : b = SSet.yonedaEquiv.symm (SSet.yonedaEquiv b) :=
      (Equiv.symm_apply_apply _ _).symm
    conv_lhs => rw [h1, ← hp]
    rfl
  have hex : ∀ (c : SimplexCategoryᵒᵖ) (s : (∂Δ[n] : SSet.{u}).obj c), ∃! y : Y.obj c,
      u.app c s = orbitPair G P Y (P.map (SSet.stdSimplex.objEquiv s.1).op p) y := fun c s => by
    refine existsUnique_orbitPair hfree _ _ ?_
    obtain ⟨x, hx⟩ := Quot.exists_rep (u.app c s)
    have h : (orbitProdMap P f).app c (u.app c s) = b.app c s.1 :=
      congrArg (fun φ => φ.app c s) sq.w
    rw [hb, ← hx] at h
    rw [← hx]
    exact congrArg ((orbitFst G P Y').app c) h
  choose y hy huniq using hex
  let F : (∂Δ[n] : SSet.{u}) ⟶ Y :=
    { app := fun c => ↾fun s => y c s
      naturality := fun c d θ => by
        ext s
        refine (huniq d _ _ ?_).symm
        refine ((congrArg (fun φ => φ s) (u.naturality θ)).trans
          ((congrArg ((orbitProd G P Y).map θ) (hy c s)).trans
            (map_orbitPair G P Y θ _ _))).trans ?_
        exact congrArg (fun q => orbitPair G P Y q _)
          (Functor.map_comp_apply P _ θ p).symm }
  have hF : CommSq F (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f (SSet.yonedaEquiv.symm y') := ⟨by
    ext c s
    refine (existsUnique_orbitPair hfree (P.map (SSet.stdSimplex.objEquiv s.1).op p)
      (b.app c s.1) ?_).unique ?_ (hb c s.1)
    · rw [hb]
      rfl
    · exact (congrArg (fun φ => φ.app c s) sq.w).symm.trans
        (congrArg ((orbitProdMap P f).app c) (hy c s))⟩
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (orbitPair G P Y p (SSet.yonedaEquiv hF.lift))
      fac_left := ?_
      fac_right := ?_ }
  · ext c s
    refine (map_orbitPair G P Y _ p (SSet.yonedaEquiv hF.lift)).trans ?_
    refine Eq.trans (congrArg (orbitPair G P Y _) ?_) (hy c s).symm
    refine Eq.trans ?_ (congrArg (fun φ => φ.app c s) hF.fac_left : hF.lift.app c s.1 = y c s)
    conv_rhs => rw [← (Equiv.symm_apply_apply SSet.yonedaEquiv hF.lift)]
    rfl
  · ext c s
    refine Eq.trans ?_ (hb c s).symm
    refine (congrArg ((orbitProdMap P f).app c)
      (map_orbitPair G P Y _ p (SSet.yonedaEquiv hF.lift))).trans ?_
    refine congrArg (orbitPair G P Y' _) ?_
    refine Eq.trans ?_ (congrArg (fun φ => φ.app c s) hF.fac_right)
    refine congrArg (f.app c) ?_
    conv_rhs => rw [← (Equiv.symm_apply_apply SSet.yonedaEquiv hF.lift)]
    rfl

omit hfree in
/-- Composition commutes with the passage to lifts over the orbits. -/
theorem equivariantPostcomp_comp_orbitLift_ι (f : Y ⟶ Y') [IsModHom G f] [IsModHom G (𝟙 P)] :
    equivariantPostcomp (G := G) P f ≫ orbitLift Y' (𝟙 P) ≫
        (liftSpace (orbitFst G P Y') (orbitMap (𝟙 P))).ι =
      orbitLift Y (𝟙 P) ≫ (liftSpace (orbitFst G P Y) (orbitMap (𝟙 P))).ι ≫
        (ihom (orbitSSet G P)).map (orbitProdMap P f) := by
  ext n a
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext x
  induction x using Quot.ind with
  | _ p => rfl

omit hfree in
/-- The map of orbits lies over the orbits of the first factor. -/
theorem orbitProdMap_comp_orbitFst (f : Y ⟶ Y') [IsModHom G f] :
    orbitProdMap (G := G) P f ≫ orbitFst G P Y' = orbitFst G P Y := by
  ext c x
  induction x using Quot.ind with
  | _ x => rfl

/-- **An equivariant trivial fibration induces one of spaces of equivariant maps out of a free
simplicial set.** -/
theorem hasLiftingProperty_equivariantPostcomp (f : Y ⟶ Y') [IsModHom G f]
    (hf : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι f)
    {A A' : SSet.{u}} (i : A ⟶ A') [Mono i] :
    HasLiftingProperty i (equivariantPostcomp (G := G) P f) := by
  have := isModHom_id (G := G) (P := P)
  have := isIso_orbitLift (Y := Y) (𝟙 P) hfree
  have := isIso_orbitLift (Y := Y') (𝟙 P) hfree
  let K := orbitSSet G P
  let q := orbitFst G P Y
  let q' := orbitFst G P Y'
  let h := orbitProdMap (G := G) P f
  have hh : (MorphismProperty.monomorphisms SSet.{u}).rlp h := by
    rw [SSet.rlp_monomorphisms]
    intro _ _ j hj
    obtain ⟨m⟩ := hj
    have := hf m
    exact hasLiftingProperty_boundary_orbitProdMap hfree f m
  refine ⟨fun {a b} sq => ?_⟩
  let v : orbitSSet G P ⟶ orbitSSet G P := orbitMap (𝟙 P)
  let ι₀ := (liftSpace q v).ι
  let ι₁ := (liftSpace q' v).ι
  have : Mono (K ◁ i) := ⟨fun {Z} g g' w => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using w =≫ fst _ _) ((cancel_mono i).1 (by simpa using w =≫ snd _ _))⟩
  have : HasLiftingProperty ((tensorLeft K).map i) h := hh _ this
  have : HasLiftingProperty i ((ihom K).map h) :=
    ((ihom.adjunction K).hasLiftingProperty_iff i h).1 inferInstance
  have e := equivariantPostcomp_comp_orbitLift_ι (P := P) (G := G) f
  have sq' : CommSq (a ≫ orbitLift Y (𝟙 P) ≫ ι₀) i ((ihom K).map h)
      (b ≫ orbitLift Y' (𝟙 P) ≫ ι₁) := ⟨by
    rw [← Category.assoc i, ← sq.w]
    simp only [Category.assoc]
    exact (congrArg (a ≫ ·) e).symm⟩
  have hl : sq'.lift ≫ (ihom K).map q = SSet.const (homVertex v) := by
    rw [show q = h ≫ q' from (orbitProdMap_comp_orbitFst f).symm, Functor.map_comp,
      sq'.fac_right_assoc]
    refine Eq.trans ?_ ((congrArg (fun t => b ≫ orbitLift Y' (𝟙 P) ≫ t)
      (liftSpace_ι_map q' v)).trans ((congrArg (b ≫ ·) (SSet.comp_const _ _)).trans
        (SSet.comp_const _ _)))
    simp only [Category.assoc]
    rfl
  refine CommSq.HasLift.mk'
    { l := SSet.Subcomplex.lift sq'.lift (range_le_liftSpace hl) ≫ inv (orbitLift Y (𝟙 P))
      fac_left := ?_
      fac_right := ?_ }
  · rw [← Category.assoc, IsIso.comp_inv_eq, ← cancel_mono ι₀, Category.assoc,
      SSet.Subcomplex.lift_ι, sq'.fac_left, Category.assoc]
  · rw [← cancel_mono (orbitLift Y' (𝟙 P)), ← cancel_mono ι₁]
    simp only [Category.assoc]
    rw [e, IsIso.inv_hom_id_assoc, SSet.Subcomplex.lift_ι_assoc, sq'.fac_right]

/-- **An equivariant weak homotopy equivalence of Kan complexes induces a weak homotopy
equivalence of spaces of equivariant maps out of a free simplicial set.** -/
theorem isWeakEquivalence_equivariantPostcomp [SSet.KanComplex Y] [SSet.KanComplex Y']
    (f : Y ⟶ Y') [IsModHom G f] (hf : HigherCat.IsWeakEquivalence f) :
    HigherCat.IsWeakEquivalence (equivariantPostcomp (G := G) P f) := by
  have := isModHom_id (G := G) (P := Y')
  have := isModHom_id (G := G) (P := Y)
  let _ := hoPullbackModObj (G := G) f (𝟙 Y')
  have hfst := isModHom_hoPullback_fst (G := G) f (𝟙 Y')
  have hsnd := isModHom_hoPullback_snd (G := G) f (𝟙 Y')
  let s : Y ⟶ hoPullback f (𝟙 Y') := hoPullback.lift
    (show 𝟙 Y ≫ f = f ≫ 𝟙 Y' by simp)
  have hs : IsModHom G s := isModHom_hoPullback_lift f (𝟙 Y') _
  have hM := kanComplex_hoPullback f (𝟙 Y')
  have := fibration_hoPullback_fst f (𝟙 Y')
  have := fibration_hoPullback_snd f (𝟙 Y')
  have h₁ := isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence f
    (isWeakEquivalence_id Y')
  have hsf : s ≫ hoPullback.fst f (𝟙 Y') = 𝟙 Y := hoPullback.lift_fst _
  have hss : s ≫ hoPullback.snd f (𝟙 Y') = f := hoPullback.lift_snd _
  have hs' : HigherCat.IsWeakEquivalence s :=
    h₁.of_comp_right (by rw [hsf]; exact isWeakEquivalence_id Y)
  have h₂ : HigherCat.IsWeakEquivalence (hoPullback.snd f (𝟙 Y')) :=
    hs'.of_comp_left (by rw [hss]; exact hf)
  have t₁ : HigherCat.IsWeakEquivalence
      (equivariantPostcomp (G := G) P (hoPullback.fst f (𝟙 Y'))) :=
    isWeakEquivalence_of_rlp fun i _ => hasLiftingProperty_equivariantPostcomp hfree _
      (fun _ => hasLiftingProperty_of_fibration_of_isWeakEquivalence h₁ _) i
  have t₂ : HigherCat.IsWeakEquivalence
      (equivariantPostcomp (G := G) P (hoPullback.snd f (𝟙 Y'))) :=
    isWeakEquivalence_of_rlp fun i _ => hasLiftingProperty_equivariantPostcomp hfree _
      (fun _ => hasLiftingProperty_of_fibration_of_isWeakEquivalence h₂ _) i
  have t₀ : HigherCat.IsWeakEquivalence (equivariantPostcomp (G := G) P s) := by
    refine t₁.of_comp_right ?_
    have : IsModHom G (s ≫ hoPullback.fst f (𝟙 Y')) := hsf.symm ▸ isModHom_id
    rw [equivariantPostcomp_comp]
    simp only [hsf, equivariantPostcomp_id]
    exact isWeakEquivalence_id _
  have : IsModHom G (s ≫ hoPullback.snd f (𝟙 Y')) := hss.symm ▸ inferInstance
  have e := equivariantPostcomp_comp (G := G) (P := P) s (hoPullback.snd f (𝟙 Y'))
  simp only [hss] at e
  rw [← e]
  exact t₀.comp t₂

end CobordismLow
