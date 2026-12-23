import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ClosedValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Zigzag
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.RigidAdjunction

/-!
# Pastings of framed adjunctions on circles under the oriented class

Framed adjunctions between bordisms over the oriented elbows lie over adjunctions of the elbows.
The oriented coevaluation has no automorphisms, so these are the birth, death and saddles, and
pastings of framed units, counits and isomorphisms which merge, create or kill circles
`(L ≫ w) ≫ ev` lie over the operations of the oriented circle.

## Main results

* `CobordismLow.FramedTwoCell.Underlies.exists_adjunction`: adjunctions lie over adjunctions.
* `CobordismLow.FramedModel.underlies_circleOne`, `underlies_circleCounit`,
  `underlies_circleMul`, `underlies_circlePair`: the operations.
-/

open CategoryTheory Bicategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData

noncomputable section

namespace CobordismLow

variable {x y z : FramedPoints} {X' Y' Z' : BordismPoints ℤˣ}

/-- Composites of the bicategory lie over composites. -/
theorem FramedBordism.Underlies.hcomp {M : x ⟶ y} {N : y ⟶ z} {A : X' ⟶ Y'} {B : Y' ⟶ Z'}
    (hA : FramedBordism.Underlies M A) (hB : FramedBordism.Underlies N B) :
    FramedBordism.Underlies (M ≫ N) (A ≫ B) :=
  hA.comp hB

namespace FramedTwoCell.Underlies

/-- Isomorphisms lie over isomorphisms. -/
theorem exists_iso {M N : x ⟶ y} {A B : X' ⟶ Y'} (hA : FramedBordism.Underlies M A)
    (hB : FramedBordism.Underlies N B) (e : M ≅ N) :
    ∃ e' : A ≅ B, Underlies e.hom e'.hom ∧ Underlies e.inv e'.inv := by
  obtain ⟨f, hf⟩ := exists_cell hA hB e.hom
  obtain ⟨g, hg⟩ := exists_cell hB hA e.inv
  exact ⟨⟨f, g, (e.hom_inv_id ▸ hf.comp hg).unique (.id hA),
    (e.inv_hom_id ▸ hg.comp hf).unique (.id hB)⟩, hf, hg⟩

/-- Adjunctions lie over adjunctions. -/
theorem exists_adjunction {f : x ⟶ y} {g : y ⟶ x} {f' : X' ⟶ Y'} {g' : Y' ⟶ X'}
    (hf : FramedBordism.Underlies f f') (hg : FramedBordism.Underlies g g') (adj : f ⊣ g) :
    ∃ adj' : f' ⊣ g', Underlies adj.unit adj'.unit ∧ Underlies adj.counit adj'.counit := by
  obtain ⟨η, hη⟩ := exists_cell (.id hf.source) (hf.hcomp hg) adj.unit
  obtain ⟨ε, hε⟩ := exists_cell (hg.hcomp hf) (.id hf.target) adj.counit
  have left := (hη.whiskerRight hf).comp ((associator hf hg hf).comp (whiskerLeft hf hε))
  have left₀ := (leftUnitor hf).comp ((rightUnitor hf).inv (e := ρ_ f))
  have right := (whiskerLeft hg hη).comp (((associator hg hf hg).inv (e := α_ g f g)).comp
    (hε.whiskerRight hg))
  have right₀ := (rightUnitor hg).comp ((leftUnitor hg).inv (e := λ_ g))
  have e₁ : adj.unit ▷ f ≫ (α_ f g f).hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv := by
    simpa [leftZigzag, bicategoricalComp] using adj.left_triangle
  have e₂ : g ◁ adj.unit ≫ (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv := by
    simpa [rightZigzag, bicategoricalComp] using adj.right_triangle
  rw [e₁] at left
  rw [e₂] at right
  refine ⟨⟨η, ε, ?_, ?_⟩, hη, hε⟩
  · simpa [leftZigzag, bicategoricalComp] using left.unique left₀
  · simpa [rightZigzag, bicategoricalComp] using right.unique right₀

end FramedTwoCell.Underlies

namespace FramedModel

open FramedTwoCell
open Canon.Bord2.Oriented (pointCellData)

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

open scoped MonObj ComonObj

/-- The oriented elbow of a point is a left adjoint without automorphisms. -/
theorem rigid_coev :
    ∀ t : (pointCellData (1 : ℤˣ)).coev ⟶ (pointCellData (1 : ℤˣ)).coev, IsIso t → t = 𝟙 _ :=
  fun t ht ↦ @eq_id_of_isIso_coevaluation 1 t ht

variable {L R : x ⟶ y} {ev : y ⟶ x} (adjL : L ⊣ ev) (adjR : ev ⊣ R) {v : y ⟶ x}
  (hv : FramedBordism.Underlies v (pointCellData (1 : ℤˣ)).ev) (κ : ev ≅ v)
  {w₀ wp wq ws wm t : y ⟶ y} {σ₀ σp σq σs : x ⟶ y}
  (hσ₀ : FramedBordism.Underlies σ₀ (pointCellData (1 : ℤˣ)).coev)
  (hσp : FramedBordism.Underlies σp (pointCellData (1 : ℤˣ)).coev)
  (hσq : FramedBordism.Underlies σq (pointCellData (1 : ℤˣ)).coev)
  (hσs : FramedBordism.Underlies σs (pointCellData (1 : ℤˣ)).coev)

include hv hσ₀ in
/-- A birth of a circle lies over the birth. -/
theorem underlies_circleOne (i : L ≅ L ≫ w₀) (a : L ≫ w₀ ≅ σ₀) :
    Underlies ((adjL.unit ≫ i.hom ▷ ev) ≫ (whiskerRightIso a ev ≪≫ whiskerLeftIso σ₀ κ).hom)
      η[orientedCircle] := by
  obtain ⟨L', hL, -⟩ := FramedBordism.exists_underlies L hσ₀.source hσ₀.target
  obtain ⟨w', hw, -⟩ := FramedBordism.exists_underlies w₀ hσ₀.target hσ₀.target
  obtain ⟨e', he, -⟩ := FramedBordism.exists_underlies ev hσ₀.target hσ₀.source
  obtain ⟨adjL', hη, -⟩ := Underlies.exists_adjunction hL he adjL
  obtain ⟨i', hi, -⟩ := Underlies.exists_iso hL (hL.hcomp hw) i
  obtain ⟨a', ha, -⟩ := Underlies.exists_iso (hL.hcomp hw) hσ₀ a
  obtain ⟨κ', hκ, -⟩ := Underlies.exists_iso he hv κ
  have h := (hη.comp (hi.whiskerRight he)).comp
    ((ha.whiskerRight he).comp (Underlies.whiskerLeft hσ₀ hκ))
  rw [circleOne_of_rigid ((pointCellData (1 : ℤˣ)).coevAdjunction
    (Canon.Bord2.Oriented.isCoherent_pointCellData 1)) rigid_coev adjL' κ' i' a'] at h
  exact h

include hv hσ₀ in
/-- A death of a circle lies over the death. -/
theorem underlies_circleCounit (e : L ≫ w₀ ≅ R) (a : L ≫ w₀ ≅ σ₀) :
    Underlies ((whiskerRightIso a ev ≪≫ whiskerLeftIso σ₀ κ).inv ≫ e.hom ▷ ev ≫ adjR.counit)
      ε[orientedCircle] := by
  obtain ⟨L', hL, -⟩ := FramedBordism.exists_underlies L hσ₀.source hσ₀.target
  obtain ⟨R', hR, -⟩ := FramedBordism.exists_underlies R hσ₀.source hσ₀.target
  obtain ⟨w', hw, -⟩ := FramedBordism.exists_underlies w₀ hσ₀.target hσ₀.target
  obtain ⟨e', he, -⟩ := FramedBordism.exists_underlies ev hσ₀.target hσ₀.source
  obtain ⟨adjR', -, hε⟩ := Underlies.exists_adjunction he hR adjR
  obtain ⟨i', hi, -⟩ := Underlies.exists_iso (hL.hcomp hw) hR e
  obtain ⟨a', -, ha⟩ := Underlies.exists_iso (hL.hcomp hw) hσ₀ a
  obtain ⟨κ', -, hκ⟩ := Underlies.exists_iso he hv κ
  have h := ((Underlies.whiskerLeft hσ₀ hκ).comp (ha.whiskerRight he)).comp
    ((hi.whiskerRight he).comp hε)
  rw [circleCounit_of_rigid ((pointCellData (1 : ℤˣ)).evAdjunction
    (Canon.Bord2.Oriented.isCoherent_pointCellData 1)) rigid_coev adjR' κ' i' a'] at h
  exact h

include hv hσ₀ hσp hσq hσs in
/-- A merging of two circles lies over the product. -/
theorem underlies_circleMul {t' : pairPoints (1 : ℤˣ) ⟶ pairPoints (1 : ℤˣ)}
    (ht : FramedBordism.Underlies t t') (ι : t' ≅ 𝟙 (pairPoints (1 : ℤˣ)))
    (a₀ : L ≅ σ₀) (ap : L ≫ wp ≅ σp) (aq : L ≫ wq ≅ σq) (aS : L ≫ ws ≅ σs) (Pq : wq ≅ t)
    (A : (L ≫ wp) ≫ wq ≅ L ≫ ws) :
    Underlies (((whiskerRightIso ap ev ≪≫ whiskerLeftIso σp κ).inv ▷ (σq ≫ v) ≫
        ((L ≫ wp) ≫ ev) ◁ (whiskerRightIso aq ev ≪≫ whiskerLeftIso σq κ).inv) ≫
        ((α_ (L ≫ wp) ev ((L ≫ wq) ≫ ev)).hom ≫ (L ≫ wp) ◁ ((α_ ev (L ≫ wq) ev).inv ≫
          ((α_ ev L wq).inv ≫ adjL.counit ▷ wq ≫ (λ_ wq).hom) ▷ ev) ≫
          (α_ (L ≫ wp) wq ev).inv ≫ A.hom ▷ ev) ≫
        (whiskerRightIso aS ev ≪≫ whiskerLeftIso σs κ).hom)
      μ[orientedCircle] := by
  obtain ⟨L', hL, -⟩ := FramedBordism.exists_underlies L hσ₀.source hσ₀.target
  obtain ⟨p', hp, -⟩ := FramedBordism.exists_underlies wp hσ₀.target hσ₀.target
  obtain ⟨q', hq, -⟩ := FramedBordism.exists_underlies wq hσ₀.target hσ₀.target
  obtain ⟨s', hs, -⟩ := FramedBordism.exists_underlies ws hσ₀.target hσ₀.target
  obtain ⟨e', he, -⟩ := FramedBordism.exists_underlies ev hσ₀.target hσ₀.source
  obtain ⟨adjL', -, hε⟩ := Underlies.exists_adjunction hL he adjL
  obtain ⟨a₀', -, -⟩ := Underlies.exists_iso hL hσ₀ a₀
  obtain ⟨ap', -, hap⟩ := Underlies.exists_iso (hL.hcomp hp) hσp ap
  obtain ⟨aq', -, haq⟩ := Underlies.exists_iso (hL.hcomp hq) hσq aq
  obtain ⟨as', has, -⟩ := Underlies.exists_iso (hL.hcomp hs) hσs aS
  obtain ⟨Pq', -, -⟩ := Underlies.exists_iso hq ht Pq
  obtain ⟨A', hA, -⟩ := Underlies.exists_iso ((hL.hcomp hp).hcomp hq) (hL.hcomp hs) A
  obtain ⟨κ', hκ, hκ'⟩ := Underlies.exists_iso he hv κ
  have hpi := (Underlies.whiskerLeft hσp hκ').comp (hap.whiskerRight he)
  have hqi := (Underlies.whiskerLeft hσq hκ').comp (haq.whiskerRight he)
  have hsh := (has.whiskerRight he).comp (Underlies.whiskerLeft hσs hκ)
  have hform := (Underlies.associator (hL.hcomp hp) he ((hL.hcomp hq).hcomp he)).comp
    ((Underlies.whiskerLeft (hL.hcomp hp)
      (((Underlies.associator he (hL.hcomp hq) he).inv (e := α_ ev (L ≫ wq) ev)).comp
        ((((Underlies.associator he hL hq).inv (e := α_ ev L wq)).comp
          ((hε.whiskerRight hq).comp (Underlies.leftUnitor hq))).whiskerRight he))).comp
      (((Underlies.associator (hL.hcomp hp) hq he).inv (e := α_ (L ≫ wp) wq ev)).comp
        (hA.whiskerRight he)))
  have h := ((hpi.whiskerRight (hσq.hcomp hv)).comp
    (Underlies.whiskerLeft ((hL.hcomp hp).hcomp he) hqi)).comp (hform.comp hsh)
  rw [circleMul_of_rigid ((pointCellData (1 : ℤˣ)).coevAdjunction
    (Canon.Bord2.Oriented.isCoherent_pointCellData 1)) rigid_coev adjL' κ' a₀' ap' aq' as'
    (Pq' ≪≫ ι) A']
    at h
  exact h

include hv hσ₀ hσp hσq in
/-- A birth of two circles lies over the coproduct of the birth. -/
theorem underlies_circlePair {t' : pairPoints (1 : ℤˣ) ⟶ pairPoints (1 : ℤˣ)}
    (ht : FramedBordism.Underlies t t') (ι : t' ≅ 𝟙 (pairPoints (1 : ℤˣ)))
    (a₂ : L ≫ w₀ ≅ σ₀) (ap : L ≫ wp ≅ σp) (aq : L ≫ wq ≅ σq) (Pm : wm ≅ t)
    (i : L ≅ (L ≫ wp) ≫ wm) (e : L ≫ w₀ ≅ R) (j : (L ≫ w₀) ≫ wm ≅ L ≫ wq) :
    Underlies ((adjL.unit ≫ i.hom ▷ ev ≫ (α_ (L ≫ wp) wm ev).hom ≫
        (L ≫ wp) ◁ ((λ_ (wm ≫ ev)).inv ≫ (adjR.unit ≫ ev ◁ e.inv) ▷ (wm ≫ ev) ≫
          (α_ ev (L ≫ w₀) (wm ≫ ev)).hom ≫
            ev ◁ ((α_ (L ≫ w₀) wm ev).inv ≫ j.hom ▷ ev)) ≫
        (α_ (L ≫ wp) ev ((L ≫ wq) ≫ ev)).inv) ≫
        (whiskerRightIso ap ev ≪≫ whiskerLeftIso σp κ).hom ▷ ((L ≫ wq) ≫ ev) ≫
          (σp ≫ v) ◁ (whiskerRightIso aq ev ≪≫ whiskerLeftIso σq κ).hom)
      (η[orientedCircle] ≫ Δ[orientedCircle]) := by
  obtain ⟨L', hL, -⟩ := FramedBordism.exists_underlies L hσ₀.source hσ₀.target
  obtain ⟨R', hR, -⟩ := FramedBordism.exists_underlies R hσ₀.source hσ₀.target
  obtain ⟨w', hw, -⟩ := FramedBordism.exists_underlies w₀ hσ₀.target hσ₀.target
  obtain ⟨p', hp, -⟩ := FramedBordism.exists_underlies wp hσ₀.target hσ₀.target
  obtain ⟨q', hq, -⟩ := FramedBordism.exists_underlies wq hσ₀.target hσ₀.target
  obtain ⟨m', hm, -⟩ := FramedBordism.exists_underlies wm hσ₀.target hσ₀.target
  obtain ⟨e', he, -⟩ := FramedBordism.exists_underlies ev hσ₀.target hσ₀.source
  obtain ⟨adjL', hη, -⟩ := Underlies.exists_adjunction hL he adjL
  obtain ⟨adjR', hη', -⟩ := Underlies.exists_adjunction he hR adjR
  obtain ⟨a₂', -, -⟩ := Underlies.exists_iso (hL.hcomp hw) hσ₀ a₂
  obtain ⟨ap', hap, -⟩ := Underlies.exists_iso (hL.hcomp hp) hσp ap
  obtain ⟨aq', haq, -⟩ := Underlies.exists_iso (hL.hcomp hq) hσq aq
  obtain ⟨Pm', -, -⟩ := Underlies.exists_iso hm ht Pm
  obtain ⟨i', hi, -⟩ := Underlies.exists_iso hL ((hL.hcomp hp).hcomp hm) i
  obtain ⟨g', -, hg⟩ := Underlies.exists_iso (hL.hcomp hw) hR e
  obtain ⟨j', hj, -⟩ := Underlies.exists_iso ((hL.hcomp hw).hcomp hm) (hL.hcomp hq) j
  obtain ⟨κ', hκ, -⟩ := Underlies.exists_iso he hv κ
  have hpc := (hap.whiskerRight he).comp (Underlies.whiskerLeft hσp hκ)
  have hqc := (haq.whiskerRight he).comp (Underlies.whiskerLeft hσq hκ)
  have hform := hη.comp ((hi.whiskerRight he).comp
    ((Underlies.associator (hL.hcomp hp) hm he).comp
      ((Underlies.whiskerLeft (hL.hcomp hp)
        (((Underlies.leftUnitor (hm.hcomp he)).inv (e := λ_ (wm ≫ ev))).comp
          (((hη'.comp (Underlies.whiskerLeft he hg)).whiskerRight (hm.hcomp he)).comp
            ((Underlies.associator he (hL.hcomp hw) (hm.hcomp he)).comp
              (Underlies.whiskerLeft he
                (((Underlies.associator (hL.hcomp hw) hm he).inv
                  (e := α_ (L ≫ w₀) wm ev)).comp (hj.whiskerRight he))))))).comp
        ((Underlies.associator (hL.hcomp hp) he ((hL.hcomp hq).hcomp he)).inv
          (e := α_ (L ≫ wp) ev ((L ≫ wq) ≫ ev))))))
  have h := hform.comp ((hpc.whiskerRight ((hL.hcomp hq).hcomp he)).comp
    (Underlies.whiskerLeft (hσp.hcomp hv) hqc))
  rw [circlePair_of_rigid ((pointCellData (1 : ℤˣ)).coevAdjunction
    (Canon.Bord2.Oriented.isCoherent_pointCellData 1)) ((pointCellData (1 : ℤˣ)).evAdjunction
    (Canon.Bord2.Oriented.isCoherent_pointCellData 1)) rigid_coev adjL' adjR' κ' a₂' ap' aq'
    (Pm' ≪≫ ι) i' g' j'] at h
  exact h

end FramedModel

end CobordismLow
