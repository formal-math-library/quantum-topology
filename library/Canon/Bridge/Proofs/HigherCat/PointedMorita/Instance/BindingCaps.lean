import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingCurves
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingMoves
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingSources
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointStrands

/-!
# Binding data of arrows of pairs

For disc data of a point, an arrow of a pair into the empty family through the cap of the point,
with two paths to the entries of the side of the cap, has binding data between the pair and the
empty family; the corner arrow is that of the binding data of the cap followed by two arrows.

## Main results

* `HigherCat.Bridge.exists_bindingData_capMor`, `HigherCat.Bridge.exists_bindingData_cupMor`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open GammaFibred

namespace GammaFibred.Mor

/-- A path of two entries followed by two arrows is a pair of arrows of the entries. -/
theorem exists_tenM_eq_comp_ofArrow {P : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}
    {hP : HasSegalEquivalences P} {n : SimplexCategoryᵒᵖ}
    {Q s : P.obj (((2 : ℕ) : SegalGamma), n)} (ζ : Q ⟶ s) {b₁ b₂ : Mor hP n} {Y₁ Y₂ : Fam P n}
    (s₁ : b₁.src = Fam.ofPoint (Fam.entry s 0)) (t₁ : b₁.tgt = Y₁)
    (s₂ : b₂.src = Fam.ofPoint (Fam.entry s 1)) (t₂ : b₂.tgt = Y₂) :
    ∃ a b : Mor hP n, a.src = Fam.ofPoint (Fam.entry Q 0) ∧ a.tgt = Y₁ ∧
      b.src = Fam.ofPoint (Fam.entry Q 1) ∧ b.tgt = Y₂ ∧
      ∀ k, ∃ k', comp (comp (foldIso hP Q) (ofArrow hP ζ) rfl) (tenM b₁ b₂) k =
        comp (foldIso hP Q) (tenM a b) k' := by
  let ζ₀ := ofArrow hP ((P.map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 n))).toFunctor.map ζ)
  let ζ₁ := ofArrow hP ((P.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 n))).toFunctor.map ζ)
  refine ⟨comp ζ₀ b₁ s₁.symm, comp ζ₁ b₂ s₂.symm, rfl, t₁, rfl, t₂, fun k => ?_⟩
  have hk : (tenM ζ₀ ζ₁).tgt = (tenM b₁ b₂).src := congrArg₂ Fam.append s₁.symm s₂.symm
  refine ⟨Fam.ofPoint_two Q, (comp_assoc hP (foldIso hP Q) (ofArrow hP ζ)
    (tenM b₁ b₂) rfl k).trans (comp_congr hP rfl ?_ _ _)⟩
  exact (comp_congr hP (ofArrow_two hP ζ) rfl _ hk).trans
    (tenM_comp ζ₀ b₁ ζ₁ b₂ s₁.symm s₂.symm).symm

end GammaFibred.Mor

namespace Bridge

open Canon (bindingShape bindingMap)
open Canon.FoldGrid Canon.Planar
open GammaFibred PointedMorita

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))

/-- Chains of points of two entries in the ground are the tensor products of their entries. -/
theorem ofPoint_groundObj_two
    (s : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋0⦌) :
    Fam.ofPoint (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 s) =
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).ten
        (Fam.ofPoint (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 s) 0))
        (Fam.ofPoint (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 s) 1)) :=
  Fam.ofPoint_two _

/-- The exchanged side of the cup is the pair of a downward and an upward strand. -/
theorem swapPoint_cupSide
    (x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌) :
    swapPoint S (curveVertex cupSideCurve (Curve.isValid_pair false _ _)
        (sndVertex 0 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
        (bindingShape_len_le_one zero_le_one zero_le_one) x) =
      curveVertex (p' := toCanonGamma.obj ((2 : ℕ) : SegalGamma))
        (Curve.pair false (strandTag 2 0) (strandTag 2 1))
        (Curve.isValid_pair false _ _) (sndVertex 0 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
        (bindingShape_len_le_one zero_le_one zero_le_one) x := by
  unfold swapPoint imagePoint
  rw [bindingMap_id]
  refine map_curveVertex_push hgood _ _ (Curve.Restricts.pairTags false ?_ ?_) _ _ _ _ x <;>
    exact Canon.SegalGamma.Hom.ext (funext fun c => by fin_cases c; rfl)

variable {x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌}

/-- **Binding data of an arrow of a pair through the cap.** -/
theorem exists_bindingData_capMor (c : DiscData x)
    {Y₁ Y₂ : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Ob 0}
    {x₁ x₂ : (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj
      (((1 : ℕ) : SegalGamma), op ⦋0⦌)}
    {Z : (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj (((2 : ℕ) : SegalGamma), op ⦋0⦌)}
    {W : (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj (((0 : ℕ) : SegalGamma), op ⦋0⦌)}
    (hZ : Z = (curveFun S one_le_two hgood one_pos one_lt_two (q := ((2 : ℕ) : SegalGamma))
      (C := sideCurve) (Curve.isValid_pair true _ _) zero_le_one).obj
        ⟨(toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x⟩)
    (hW : W = (curveFun S one_le_two hgood one_pos one_lt_two (q := ((0 : ℕ) : SegalGamma))
      (C := Curve.empty _ (Canon.SegalGamma.mk 0) ⦋0⦌) (Curve.isValid_empty _) zero_le_one).obj
        ⟨(toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x⟩)
    (u₁ : x₁ ⟶ Fam.entry Z 0) (u₂ : x₂ ⟶ Fam.entry Z 1) (v : Fam.fold Z ⟶ Fam.fold W)
    (hv : HoPoint.arrow v = HoArrow.ofEdge ((edgeMap S hgood one_lt_two
      (q := ((1 : ℕ) : SegalGamma)) (E := Curve.cap (𝟙 (Canon.SegalGamma.mk 1)))
      (Curve.isValid_cap _) zero_le_one).app (op ⦋0⦌)
        ((toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x)))
    (hu₁ : (weakCalculus (isSegalDiagram_bindingCells S hgood)).IsPath
      (n := 0) (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood))
          u₁))
    (hu₂ : (weakCalculus (isSegalDiagram_bindingCells S hgood)).IsPath
      (n := 0) (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood))
          u₂))
    (hY₁ : (groundHom (isSegalDiagram_bindingCells S hgood)).ob Y₁ = Fam.ofPoint x₁) (hY₂ :
        (groundHom (isSegalDiagram_bindingCells S hgood)).ob Y₂ = Fam.ofPoint x₂) :
    ∃
      (L : BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
        (Mor.capMor (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood)) u₁ u₂ v)
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).ten Y₁ Y₂) ((groundCalculus
            (isSegalDiagram_bindingCells S hgood)).unit 0))
      (a b : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0),
      L.E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFst hgood c.straight c.straight_inert)) ∧
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).src a = Fam.ofPoint (Fam.entry
          (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
        (Canon.FoldGrid.pairPoint hgood c.straight c.straight_inert
          (bindingShape 0 0) (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0)
          mem_upTo_zero_zero)) 0) ∧
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).tgt a = Y₁ ∧
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).src b = Fam.ofPoint (Fam.entry
          (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
        (Canon.FoldGrid.pairPoint hgood c.straight c.straight_inert
          (bindingShape 0 0) (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0)
          mem_upTo_zero_zero)) 1) ∧
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).tgt b = Y₂ ∧
      ∃ k, L.p = (groundCalculus (isSegalDiagram_bindingCells S hgood)).comp
        (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
            (isSegalDiagram_bindingCells S hgood))) (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
        (Canon.FoldGrid.pairPoint hgood c.straight c.straight_inert
          (bindingShape 0 0) (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0)
          mem_upTo_zero_zero)))
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).tenM a b) k := by
  obtain ⟨ζ, e₁, e₀, h₁, h₀, L, hLE, hLp⟩ := exists_bindingData_cap S hgood c
  set s := curveVertex sideCurve (Curve.isValid_pair true _ _) (sndVertex 1 ≫ sndCollapse) 1
    (𝟙 ⦋0⦌) hgood (bindingShape_len_le_one zero_le_one zero_le_one) x
  obtain rfl : Z = chainObj S hgood ((2 : ℕ) : SegalGamma) 0 s :=
    hZ.trans (chainObj_curveVertex S hgood (q := ((2 : ℕ) : SegalGamma)) _ _ _ x).symm
  obtain rfl : W = chainObj S hgood ((0 : ℕ) : SegalGamma) 0 _ :=
    hW.trans (chainObj_curveVertex S hgood (q := ((0 : ℕ) : SegalGamma)) _
      (sndVertex 0 ≫ sndCollapse) (bindingShape_len_le_one zero_le_one zero_le_one) x).symm
  have he := edgeArrow_curveVertex_eq_ofFold S hgood (Curve.isValid_cap _) sndCollapse
    (bindingShape_len_le_one zero_le_one le_rfl) h₁ h₀ rfl rfl v hv
  obtain ⟨L₁, hE₁, hp₁, -⟩ := BindingData.exists_of_eq L (ofPoint_groundObj_two S hgood s)
    (show _ = (groundCalculus (isSegalDiagram_bindingCells S hgood)).unit 0 from Fam.ext' rfl fun a
        => a.elim0)
  have hvert : ∀ {k : ℕ} (t : ((S.moritaGamma 2).obj
      (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))) _⦋0⦌),
      (groundHom (isSegalDiagram_bindingCells S hgood)).ob (Fam.ofPoint (groundObj S hgood (k :
          SegalGamma) 0 t)) =
        Fam.ofPoint (chainObj S hgood (k : SegalGamma) 0 t) := fun t =>
    (Fam.mapFam_ofPoint _ _).trans (congrArg Fam.ofPoint (groundMap_groundObj S hgood t))
  have hent : ∀ i : Fin 2, (groundHom (isSegalDiagram_bindingCells S hgood)).ob
      (Fam.ofPoint (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 s) i)) =
        Fam.ofPoint (Fam.entry (chainObj S hgood ((2 : ℕ) : SegalGamma) 0 s) i) := fun i =>
    (Fam.mapFam_ofPoint _ _).trans (congrArg Fam.ofPoint ((Fam.map_entry _ _ i).trans
      (congrArg (fun t => Fam.entry t i) (groundMap_groundObj S hgood s))))
  have es : (weakCalculus (isSegalDiagram_bindingCells S hgood)).src (edgeArrow S hgood _ h₁ h₀) =
      (groundHom (isSegalDiagram_bindingCells S hgood)).ob
      ((groundCalculus (isSegalDiagram_bindingCells S hgood)).ten
        (Fam.ofPoint (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 s) 0))
        (Fam.ofPoint (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 s) 1))) :=
    ((show _ = Fam.ofPoint (chainObj S hgood ((2 : ℕ) : SegalGamma) 0 s) from rfl).trans
      (hvert (k := 2) s).symm).trans (congrArg _ (ofPoint_groundObj_two S hgood s))
  have et : (weakCalculus (isSegalDiagram_bindingCells S hgood)).tgt (edgeArrow S hgood _ h₁ h₀) =
      (groundHom (isSegalDiagram_bindingCells S hgood)).ob ((groundCalculus
          (isSegalDiagram_bindingCells S hgood)).unit 0) := by
    rw [(groundHom (isSegalDiagram_bindingCells S hgood)).ob_unit]
    exact Fam.ext' rfl fun a => a.elim0
  obtain ⟨L', b₁, b₂, hE', s₁, t₁, s₂, t₂, hp⟩ := L₁.exists_moveLeft_tenM
    (groundChainsMap_ob_injective (isSegalDiagram_bindingCells S hgood) 0) (fun _ => trivial) es et
        hu₁ hu₂ hY₁.symm
    (hent 0).symm hY₂.symm (hent 1).symm (Fam.ofPoint_two _).symm
  obtain ⟨L'', hE'', hp'', -⟩ := L'.exists_of_arrow_eq
    ((weakCalculus (isSegalDiagram_bindingCells S hgood)).comp_congr (f := (weakCalculus
        (isSegalDiagram_bindingCells S hgood)).tenM (n := 0)
      (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood)) u₁)
      (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood)) u₂)) rfl
          he (Fam.ofPoint_two _).symm)
  obtain ⟨a, b, as, at', bs, bt, hab⟩ :=
    Mor.exists_tenM_eq_comp_ofArrow (hP := (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
        (isSegalDiagram_bindingCells S hgood)))) (groundPath S hgood ζ e₁ e₀) s₁ t₁ s₂ t₂
  have k : (groundCalculus (isSegalDiagram_bindingCells S hgood)).tgt (Mor.comp (Mor.foldIso
      (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S
      hgood))) _)
      (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))) (groundPath S hgood ζ e₁ e₀)) rfl) =
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).src ((groundCalculus
          (isSegalDiagram_bindingCells S hgood)).tenM b₁ b₂) := by
    rw [(groundCalculus (isSegalDiagram_bindingCells S hgood)).src_tenM, s₁, s₂]
    exact Fam.ofPoint_two _
  obtain ⟨k', e⟩ := hab k
  refine ⟨L'', a, b, hE''.trans (hE'.trans (hE₁.trans hLE)), as, at', bs, bt, k', ?_⟩
  exact hp''.trans ((hp ((congrArg (groundCalculus (isSegalDiagram_bindingCells S hgood)).tgt
      (hp₁.trans hLp)).trans k)).trans
    (((groundCalculus (isSegalDiagram_bindingCells S hgood)).comp_congr (hp₁.trans hLp) rfl
        _).trans e))

/-- **Binding data of an arrow of a pair through the cup.** -/
theorem exists_bindingData_cupMor (c : DiscData x)
    {Y₁ Y₂ : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Ob 0}
    {x₁ x₂ : (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj
      (((1 : ℕ) : SegalGamma), op ⦋0⦌)}
    {Z : (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj (((2 : ℕ) : SegalGamma), op ⦋0⦌)}
    {W : (hoFunctor (isSegalDiagram_bindingCells S hgood)).obj (((0 : ℕ) : SegalGamma), op ⦋0⦌)}
    (hZ : Z = (curveFun S one_le_two hgood one_pos one_lt_two (q := ((2 : ℕ) : SegalGamma))
      (C := Curve.pair false (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_pair false _ _)
      zero_le_one).obj
        ⟨(toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x⟩)
    (hW : W = (curveFun S one_le_two hgood one_pos one_lt_two (q := ((0 : ℕ) : SegalGamma))
      (C := Curve.empty _ (Canon.SegalGamma.mk 0) ⦋0⦌) (Curve.isValid_empty _) zero_le_one).obj
        ⟨(toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x⟩)
    (v : Fam.fold W ⟶ Fam.fold Z) (u₁ : Fam.entry Z 0 ⟶ x₁) (u₂ : Fam.entry Z 1 ⟶ x₂)
    (hv : HoPoint.arrow v = HoArrow.ofEdge ((edgeMap S hgood one_lt_two
      (q := ((1 : ℕ) : SegalGamma)) (E := cupCurve)
      (Curve.isValid_cup _) zero_le_one).app (op ⦋0⦌)
        ((toCells S ((1 : ℕ) : SegalGamma) 0 0).app (op ⦋0⦌) x)))
    (hu₁ : (weakCalculus (isSegalDiagram_bindingCells S hgood)).IsPath
      (n := 0) (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood))
          u₁))
    (hu₂ : (weakCalculus (isSegalDiagram_bindingCells S hgood)).IsPath
      (n := 0) (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood))
          u₂))
    (hY₁ : (groundHom (isSegalDiagram_bindingCells S hgood)).ob Y₁ = Fam.ofPoint x₁) (hY₂ :
        (groundHom (isSegalDiagram_bindingCells S hgood)).ob Y₂ = Fam.ofPoint x₂) :
    ∃
      (L : BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
        (Mor.cupMor (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood)) v u₁ u₂)
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).unit 0) ((groundCalculus
            (isSegalDiagram_bindingCells S hgood)).ten Y₁ Y₂))
      (a b : (groundCalculus (isSegalDiagram_bindingCells S hgood)).Mor 0),
      L.E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFstRev hgood c.negated c.negated_inert)) ∧
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).src a = Fam.ofPoint (Fam.entry
          (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
        (swapPoint S (Canon.FoldGrid.reversedPairPoint hgood c.negated
          c.negated_inert (bindingShape 0 0) (bindingShape_len_le_one zero_le_one zero_le_one)
          (upTo _ 0) mem_upTo_zero_zero_rev))) 0) ∧
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).tgt a = Y₁ ∧
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).src b = Fam.ofPoint (Fam.entry
          (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
        (swapPoint S (Canon.FoldGrid.reversedPairPoint hgood c.negated
          c.negated_inert (bindingShape 0 0) (bindingShape_len_le_one zero_le_one zero_le_one)
          (upTo _ 0) mem_upTo_zero_zero_rev))) 1) ∧
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).tgt b = Y₂ ∧
      ∃ k, L.o = (groundCalculus (isSegalDiagram_bindingCells S hgood)).comp
        (Mor.foldIso (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
            (isSegalDiagram_bindingCells S hgood))) (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
        (swapPoint S (Canon.FoldGrid.reversedPairPoint hgood c.negated
          c.negated_inert (bindingShape 0 0) (bindingShape_len_le_one zero_le_one zero_le_one)
          (upTo _ 0) mem_upTo_zero_zero_rev))))
        ((groundCalculus (isSegalDiagram_bindingCells S hgood)).tenM a b) k := by
  obtain ⟨ζ, e₁, e₀, h₁, h₀, L, hLE, hLo⟩ := exists_bindingData_cup S hgood c
  set s := swapPoint S (curveVertex cupSideCurve (Curve.isValid_pair false _ _)
    (sndVertex 0 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
    (bindingShape_len_le_one zero_le_one zero_le_one) x) with hs
  have hswap : s = curveVertex (Curve.pair false (strandTag 2 0) (strandTag 2 1))
      (Curve.isValid_pair false _ _) (sndVertex 0 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
      (bindingShape_len_le_one zero_le_one zero_le_one) x :=
    swapPoint_cupSide S hgood x
  obtain rfl : Z = chainObj S hgood ((2 : ℕ) : SegalGamma) 0 s := by
    rw [hswap]
    exact hZ.trans (chainObj_curveVertex S hgood (q := ((2 : ℕ) : SegalGamma)) _ _ _ x).symm
  obtain rfl : W = chainObj S hgood ((0 : ℕ) : SegalGamma) 0 _ :=
    hW.trans (chainObj_curveVertex S hgood (q := ((0 : ℕ) : SegalGamma)) _
      (sndVertex 1 ≫ sndCollapse) (bindingShape_len_le_one zero_le_one zero_le_one) x).symm
  have he := edgeArrow_curveVertex_eq_ofFold S hgood (Curve.isValid_cup _) sndCollapse
    (bindingShape_len_le_one zero_le_one le_rfl) h₁ h₀ rfl rfl v hv
  obtain ⟨L₁, hE₁, -, ho₁⟩ := BindingData.exists_of_eq L
    (show _ = (groundCalculus (isSegalDiagram_bindingCells S hgood)).unit 0 from Fam.ext' rfl fun a
        => a.elim0)
    (ofPoint_groundObj_two S hgood s)
  have hent : ∀ i : Fin 2, (groundHom (isSegalDiagram_bindingCells S hgood)).ob
      (Fam.ofPoint (Fam.entry (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 s) i)) =
        Fam.ofPoint (Fam.entry (chainObj S hgood ((2 : ℕ) : SegalGamma) 0 s) i) := fun i =>
    (Fam.mapFam_ofPoint _ _).trans (congrArg Fam.ofPoint ((Fam.map_entry _ _ i).trans
      (congrArg (fun t => Fam.entry t i) (groundMap_groundObj S hgood s))))
  have es : (weakCalculus (isSegalDiagram_bindingCells S hgood)).src (edgeArrow S hgood _ h₁ h₀) =
      (groundHom (isSegalDiagram_bindingCells S hgood)).ob ((groundCalculus
          (isSegalDiagram_bindingCells S hgood)).unit 0) := by
    rw [(groundHom (isSegalDiagram_bindingCells S hgood)).ob_unit]
    exact Fam.ext' rfl fun a => a.elim0
  obtain ⟨L', b₁, b₂, hE', s₁, t₁, s₂, t₂, ho⟩ := L₁.exists_moveRight_tenM
    (groundChainsMap_ob_injective (isSegalDiagram_bindingCells S hgood) 0) es hu₁ hu₂ (hent 0).symm
        hY₁.symm (hent 1).symm
    hY₂.symm (Fam.ofPoint_two _)
  obtain ⟨L'', hE'', -, ho''⟩ := L'.exists_of_arrow_eq
    ((weakCalculus (isSegalDiagram_bindingCells S hgood)).comp_congr (g := (weakCalculus
        (isSegalDiagram_bindingCells S hgood)).tenM (n := 0)
      (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood)) u₁)
      (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_bindingCells S hgood)) u₂)) he
          rfl (Fam.ofPoint_two _))
  obtain ⟨a, b, as, at', bs, bt, hab⟩ :=
    Mor.exists_tenM_eq_comp_ofArrow (hP := (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
        (isSegalDiagram_bindingCells S hgood)))) (groundPath S hgood ζ e₁ e₀) s₁ t₁ s₂ t₂
  have k : (groundCalculus (isSegalDiagram_bindingCells S hgood)).tgt (Mor.comp (Mor.foldIso
      (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground (isSegalDiagram_bindingCells S
      hgood))) _)
      (Mor.ofArrow (hasSegalEquivalences_hoFunctor (isSegalDiagram_ground
          (isSegalDiagram_bindingCells S hgood))) (groundPath S hgood ζ e₁ e₀)) rfl) =
      (groundCalculus (isSegalDiagram_bindingCells S hgood)).src ((groundCalculus
          (isSegalDiagram_bindingCells S hgood)).tenM b₁ b₂) := by
    rw [(groundCalculus (isSegalDiagram_bindingCells S hgood)).src_tenM, s₁, s₂]
    exact Fam.ofPoint_two _
  obtain ⟨k', e⟩ := hab k
  refine ⟨L'', a, b, hE''.trans (hE'.trans (hE₁.trans hLE)), as, at', bs, bt, k', ?_⟩
  exact ho''.trans ((ho ((congrArg (groundCalculus (isSegalDiagram_bindingCells S hgood)).tgt
      (ho₁.trans hLo)).trans k)).trans
    (((groundCalculus (isSegalDiagram_bindingCells S hgood)).comp_congr (ho₁.trans hLo) rfl
        _).trans e))

end Bridge

end HigherCat
