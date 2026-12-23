/-
Unit laws of the interchange isomorphism.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Operations
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeCanonical.Units
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence

/-!
# Unit laws of the interchange isomorphism

Next to two vacuum sectors in one of the two rows the interchange isomorphism, followed by the
presentation of their fusion as a vacuum sector and by the unitor, is the horizontal fusion of
the two unitors.

## Main results

* `FieldTheoryResults.ConformalNets.IsHorizontalValue.isPairMap`: a value over the identity of the middle
  net is a fused map.
* `FieldTheoryResults.ConformalNets.Operations.IsInterchangeIso.comp_topUnit`,
  `FieldTheoryResults.ConformalNets.Operations.IsInterchangeIso.comp_bottomUnit`: the two unit laws.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.StandardForm ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

section

variable {A B C : FiniteNet} {D E E' : Defect A B} {P Q Q' : Defect B C} {R O O' : Defect A C}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {φ : BicolouredNet.Fusion D.net P.net R.net} {ψ : BicolouredNet.Fusion E.net Q.net O.net}
  {ψ' : BicolouredNet.Fusion E'.net Q'.net O'.net}
  {H : DefectSector D E} {K : DefectSector P Q} {L : DefectSector R O}
  {H' : DefectSector D E'} {K' : DefectSector P Q'} {L' : DefectSector R O'}
  {c : HorizontalFusion S φ ψ H.sector K.sector L.sector}
  {c' : HorizontalFusion S φ ψ' H'.sector K'.sector L'.sector}

/-- A value of horizontal fusion over the identity of the middle net is a fused map. -/
theorem IsHorizontalValue.isPairMap {f : SectorHom ⟨A, B, D, E, H⟩ ⟨A, B, D, E', H'⟩}
    {g : SectorHom ⟨B, C, P, Q, K⟩ ⟨B, C, P, Q', K'⟩} (hs : g.src = NetIso.id B.net)
    {T : L.sector.space →L[ℂ] L'.sector.space} (h : IsHorizontalValue c c' f g T) :
    IsPairMap c c' f.toCLM g.toCLM T := by
  obtain ⟨W, hT⟩ := h
  have hW := hT.isCanonicalUnitary
  rw [hs] at hW
  obtain rfl : W = LinearIsometryEquiv.refl ℂ _ :=
    hW.unique Function.bijective_id (isCanonicalUnitary_id S)
  exact fun ξ ξ' η e => hT.map_tmul ξ ξ' η fun v => DFunLike.congr_fun e v

/-- A morphism over the identity of the middle net commutes with the gluing interval. -/
theorem SectorHom.commutesFirst (f : SectorHom ⟨A, B, D, E, H⟩ ⟨A, B, D, E', H'⟩)
    (ht : f.tgt = NetIso.id B.net) : CommutesFirst H.sector H'.sector f.toCLM := fun y =>
  f.comm_first (NetIso.id B.net) ht y

end

namespace Operations

variable {op : Operations} {A B C : FiniteNet}

/-- **The lower unit law.** -/
theorem IsInterchangeIso.comp_bottomUnit {D E : Defect A B} {P Q : Defect B C}
    {H : DefectSector D E} {K : DefectSector P Q} {L : DefectSector (op.comp D P) (op.comp E Q)}
    {L' : DefectSector (op.comp E Q) (op.comp E Q)}
    {Y : DefectSector (op.comp D P) (op.comp E Q)}
    {cL : HorizontalFusion (op.middle B) (op.fusion D P) (op.fusion E Q) H.sector K.sector
      L.sector}
    {cL' : HorizontalFusion (op.middle B) (op.fusion E Q) (op.fusion E Q) (op.vacuum E).sector
      (op.vacuum Q).sector L'.sector}
    {cY : HorizontalFusion (op.middle B) (op.fusion D P) (op.fusion E Q)
      (op.vertical H (op.vacuum E)).sector (op.vertical K (op.vacuum Q)).sector Y.sector}
    {c₀ : op.VacuumPresentation E Q} {e} (he : IsInterchangeIso cL cL' cY c₀ e)
    {bH bK b} (hbH : op.IsBottomUnit H bH) (hbK : op.IsBottomUnit K bK)
    (hb : op.IsBottomUnit L b)
    {m : (⟨A, C, op.comp E Q, op.comp E Q, L'⟩ : SectorObj) ⟶
      op.vacuumObj ⟨A, C, op.comp E Q⟩}
    (hm₁ : SectorObj.upperFunctor.map m = 𝟙 (⟨A, C, op.comp E Q⟩ : DefectObj))
    (hm : IsHorizontalValue cL' c₀ (SectorHom.id _) (SectorHom.id _) (SectorHom.toCLM m))
    {k : (⟨A, C, op.comp D P, op.comp E Q, op.vertical L L'⟩ : SectorObj) ⟶
      ⟨A, C, op.comp D P, op.comp E Q, op.vertical L (op.vacuum (op.comp E Q))⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp D P⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp E Q⟩ : DefectObj))
    (hk : op.IsVerticalValue (SectorHom.id _) m (SectorHom.toCLM k))
    {l : (⟨A, C, op.comp D P, op.comp E Q, Y⟩ : SectorObj) ⟶
      ⟨A, C, op.comp D P, op.comp E Q, L⟩}
    (hl₁ : SectorObj.upperFunctor.map l = 𝟙 (⟨A, C, op.comp D P⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, C, op.comp E Q⟩ : DefectObj))
    (hl : IsHorizontalValue cY cL bH.hom bK.hom (SectorHom.toCLM l)) :
    e.hom ≫ k ≫ b.hom = l := by
  obtain ⟨he₁, he₂, U, hU, hv⟩ := he
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [hl₁, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, he₁, hk₁, hb.1]
    exact (Category.id_comp _).trans (Category.id_comp _)
  · rw [hl₂, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, he₂, hk₂, hb.2.1]
    exact (Category.id_comp _).trans (Category.id_comp _)
  have slice : ∀ {A B : FiniteNet} {D E : Defect A B} {H : DefectSector D E} {t},
      op.IsBottomUnit H t → IsSlice (op.verticalFusion H (op.vacuum E)) (op.vacuumIso E)
        (ContinuousLinearMap.id ℂ _) (SectorHom.toCLM t.hom) := fun {_ _ _ E _ _} ht ξ η => by
    obtain ⟨w, rfl⟩ := (op.vacuumIso E).surjective η
    exact (ht.2.2.map_tmul ξ w).trans (congrArg ξ.1 ((op.vacuumIso E).symm_apply_apply w).symm)
  have hQ : IsSlice (op.verticalFusion L L') (op.vacuumIso (op.comp E Q)) (SectorHom.toCLM m)
      (SectorHom.toCLM (k ≫ b.hom)) := fun ξ η =>
    (congrArg (SectorHom.toCLM b.hom) (IsVerticalValue.apply hm₁ hk ξ ξ η fun _ => rfl)).trans
      ((slice hb ξ _).trans rfl)
  show SectorHom.toCLM (k ≫ b.hom) (SectorHom.toCLM e.hom v) = SectorHom.toCLM l v
  rw [hv]
  exact hU ⟨_, _, _, _, _, _, _, isBlackEndMap_id _, isWhiteEndMap_id _, slice hbH, slice hbK,
    hm.isPairMap rfl, hl.isPairMap (congrArg DefectHom.src hbK.1 :), hQ⟩ v

/-- **The upper unit law.** -/
theorem IsInterchangeIso.comp_topUnit {E G : Defect A B} {Q O : Defect B C}
    {H' : DefectSector E G} {K' : DefectSector Q O} {L : DefectSector (op.comp E Q) (op.comp E Q)}
    {L' : DefectSector (op.comp E Q) (op.comp G O)}
    {Y : DefectSector (op.comp E Q) (op.comp G O)}
    {cL : HorizontalFusion (op.middle B) (op.fusion E Q) (op.fusion E Q) (op.vacuum E).sector
      (op.vacuum Q).sector L.sector}
    {cL' : HorizontalFusion (op.middle B) (op.fusion E Q) (op.fusion G O) H'.sector K'.sector
      L'.sector}
    {cY : HorizontalFusion (op.middle B) (op.fusion E Q) (op.fusion G O)
      (op.vertical (op.vacuum E) H').sector (op.vertical (op.vacuum Q) K').sector Y.sector}
    {c₀ : op.VacuumPresentation E Q} {e} (he : IsInterchangeIso cL cL' cY c₀ e)
    {tH tK t} (htH : op.IsTopUnit H' tH) (htK : op.IsTopUnit K' tK) (ht : op.IsTopUnit L' t)
    {m : (⟨A, C, op.comp E Q, op.comp E Q, L⟩ : SectorObj) ⟶
      op.vacuumObj ⟨A, C, op.comp E Q⟩}
    (hm₂ : SectorObj.lowerFunctor.map m = 𝟙 (⟨A, C, op.comp E Q⟩ : DefectObj))
    (hm : IsHorizontalValue cL c₀ (SectorHom.id _) (SectorHom.id _) (SectorHom.toCLM m))
    {k : (⟨A, C, op.comp E Q, op.comp G O, op.vertical L L'⟩ : SectorObj) ⟶
      ⟨A, C, op.comp E Q, op.comp G O, op.vertical (op.vacuum (op.comp E Q)) L'⟩}
    (hk₁ : SectorObj.upperFunctor.map k = 𝟙 (⟨A, C, op.comp E Q⟩ : DefectObj))
    (hk₂ : SectorObj.lowerFunctor.map k = 𝟙 (⟨A, C, op.comp G O⟩ : DefectObj))
    (hk : op.IsVerticalValue m (SectorHom.id _) (SectorHom.toCLM k))
    {l : (⟨A, C, op.comp E Q, op.comp G O, Y⟩ : SectorObj) ⟶
      ⟨A, C, op.comp E Q, op.comp G O, L'⟩}
    (hl₁ : SectorObj.upperFunctor.map l = 𝟙 (⟨A, C, op.comp E Q⟩ : DefectObj))
    (hl₂ : SectorObj.lowerFunctor.map l = 𝟙 (⟨A, C, op.comp G O⟩ : DefectObj))
    (hl : IsHorizontalValue cY cL' tH.hom tK.hom (SectorHom.toCLM l)) :
    e.hom ≫ k ≫ t.hom = l := by
  obtain ⟨he₁, he₂, U, hU, hv⟩ := he
  refine sectorHom_eq ?_ ?_ fun v => ?_
  · rw [hl₁, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, he₁, hk₁, ht.1]
    exact (Category.id_comp _).trans (Category.id_comp _)
  · rw [hl₂, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, he₂, hk₂, ht.2.1]
    exact (Category.id_comp _).trans (Category.id_comp _)
  have hmr : ∀ y, SectorHom.toCLM m ∘L (L.sector.toBimodule.right y).unop =
      ((op.vacuum (op.comp E Q)).sector.toBimodule.right y).unop ∘L SectorHom.toCLM m := fun y =>
    (SectorHom.comm_right m y).trans (congrArg
      (fun z => ((op.vacuum (op.comp E Q)).sector.toBimodule.right z).unop ∘L SectorHom.toCLM m)
      (congrArg (fun q : DefectHom _ _ => q.iso.hom BiInterval.standard y) hm₂ :))
  show SectorHom.toCLM (k ≫ t.hom) (SectorHom.toCLM e.hom v) = SectorHom.toCLM l v
  rw [hv]
  refine hU.comp_top B.isConformal E.isDefect Q.isDefect (op.isVacuum_vacuum E)
    (op.isVacuum_vacuum Q) (op.isBimoduleUnitary_vacuumIso E) (op.isBimoduleUnitary_vacuumIso Q)
    (op.isBimoduleUnitary_vacuumIso _) htH.2.2 htK.2.2
    (SectorHom.commutesFirst tH.hom (congrArg DefectHom.tgt htH.1 :)) (hm.isPairMap rfl) hmr
    (fun ξ n η hn => ?_) (hl.isPairMap (congrArg DefectHom.src htK.1 :)) v
  exact (congrArg (SectorHom.toCLM t.hom) (IsVerticalValue.apply rfl hk ξ
    ((op.standard (op.comp E Q)).boundedVectorsComp (X := L.sector.toBimodule)
      (X' := (op.vacuum (op.comp E Q)).sector.toBimodule) (SectorHom.toCLM m) hmr ξ) η
      fun _ => rfl)).trans (ht.2.2.map_tmul
        ((op.standard (op.comp E Q)).boundedVectorsComp (X := L.sector.toBimodule)
          (X' := (op.vacuum (op.comp E Q)).sector.toBimodule) (SectorHom.toCLM m) hmr ξ) n η
        fun v => hn v)

end Operations

end FieldTheoryResults.ConformalNets

end
