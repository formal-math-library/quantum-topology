/-
The annuli from cyclic words to a circle.
-/
import Canon.Lemmas.ChainFactorization.CircleResolution.Beside
import Canon.Lemmas.ChainFactorization.CircleResolution.Twist
import Canon.Lemmas.ChainFactorization.ClosedSector.CircleUnits
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenExtension

/-!
# Annuli from cyclic words to a circle

Every based cyclic word of branes is cut out of an annulus: one side of it is an outgoing circle
and the other carries the intervals of the word.  For an object `y`, the functor
`X ↦ OC(a, X ⊗ y)` on open surfaces has a cyclic bar complex, and gluing in the annuli gives a map
from it to `OC(a, c ⊗ y)`, where `c` is the circle.  Its kernel consists of the words with a unit
off the first place, and it is onto if `a` has no circles.

* `ChainFactorization.CircleResolution.annulus`: the annulus of a word.
* `ChainFactorization.CircleResolution.circle`: gluing in the annuli.
* `ChainFactorization.CircleResolution.ker_circle`,
  `ChainFactorization.CircleResolution.circle_surjective`: the two sides.
-/

universe w v u

open scoped DirectSum

noncomputable section

namespace ChainFactorization.CircleResolution

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory TheoryCalabiYau DerivedExtension
  AnnulusFreeness ClosedSector

section Functor

variable {R : Type w} [CommRing R] {D : Type u} [Category.{v} D] [Preadditive D] [Linear R D]
  [ChainDGCategory R D] [DGSymmetricMonoidalCategory R D] {X Y Z : D}

/-- Morphisms beside an object compose. -/
theorem tensorHom_id_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) (y : D) :
    tensorHom φ (𝟙 y) ≫ tensorHom ψ (𝟙 y) = tensorHom (φ ≫ ψ) (𝟙 y) := by
  refine DirectSum.Decomposition.inductionOn (homDeg X Y) (by simp) (@fun p m => ?_)
    (fun u v hu hv => by simp only [map_add, LinearMap.add_apply, Preadditive.add_comp, hu, hv]) φ
  rw [tensorHom_comp ψ (𝟙 y) m.2 (id_mem y), mul_zero, Int.negOnePow_zero, one_smul,
    Category.comp_id]

/-- The differential of a morphism beside an object. -/
theorem d_tensorHom_id (φ : X ⟶ Y) (y : D) :
    d _ _ (tensorHom φ (𝟙 y)) = tensorHom (d X Y φ) (𝟙 y) := by
  refine DirectSum.Decomposition.inductionOn (homDeg X Y) (by simp) (@fun p m => ?_)
    (fun u v hu hv => by simp only [map_add, LinearMap.add_apply, hu, hv]) φ
  rw [d_tensorHom _ m.2, (closed D).id_mem y, map_zero, smul_zero, add_zero]

end Functor

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} (a y : OpenClosed K d L)

/-- The functor `X ↦ OC(a, X ⊗ y)` on open surfaces. -/
def besideModule : LeftModule.{u, u, u, u} K (Open K d L) :=
  homModule a (fun X => tensorObj ((openInclusion K d L).obj X) y)
    (fun X Y => (tensorHom (X := (openInclusion K d L).obj X)
      (X' := (openInclusion K d L).obj Y) (Y := y) (Y' := y)).flip (𝟙 y) ∘ₗ
        mapLinear (openInclusion K d L) X Y)
    (fun X => by
      change tensorHom ((openInclusion K d L).map (𝟙 X)) (𝟙 y) = _
      rw [(openInclusion K d L).map_id, tensorHom_id])
    (fun {X Y Z} φ ψ => by
      change tensorHom ((openInclusion K d L).map (φ ≫ ψ)) (𝟙 y) =
        tensorHom ((openInclusion K d L).map φ) (𝟙 y) ≫
          tensorHom ((openInclusion K d L).map ψ) (𝟙 y)
      rw [(openInclusion K d L).map_comp, tensorHom_id_comp])
    (fun {X Y p φ} hφ => by
      have h := tensorHom_mem ((openInclusion K d L).map_mem hφ) (id_mem y)
      rwa [add_zero] at h)
    (fun {X Y} φ => by
      change tensorHom ((openInclusion K d L).map (ChainDGCategory.d X Y φ)) (𝟙 y) =
        ChainDGCategory.d _ _ (tensorHom ((openInclusion K d L).map φ) (𝟙 y))
      rw [(openInclusion K d L).map_d, d_tensorHom_id])

/-- The values of this functor. -/
def beside (X : Open K d L) :
    (besideModule a y).obj X ≃ₗ[K] (a ⟶ tensorObj ((openInclusion K d L).obj X) y) :=
  LinearEquiv.refl K (a ⟶ tensorObj ((openInclusion K d L).obj X) y)

theorem beside_act {X Y : Open K d L} (φ : X ⟶ Y) (x : (besideModule a y).obj X) :
    beside a y Y ((besideModule a y).act φ x) =
      beside a y X x ≫ tensorHom ((openInclusion K d L).map φ) (𝟙 y) := rfl

variable (K d) in
/-- A generator of the annuli as a morphism. -/
def annulusGen (W : ClosedWord L) : (openInclusion K d L).obj
    (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W)) ⟶ oneCircle K d L :=
  PairingData.genHom (homPresentation (K := K) (d := d)) (ClosedWord.cornersEquiv L W)

variable (K d) in
/-- The annulus of a word. -/
def annulus (W : ClosedWord L) : (openInclusion K d L).obj (wordObject W) ⟶ oneCircle K d L :=
  (openInclusion K d L).map (wordHom W) ≫ annulusGen K d W

/-- The annuli beside `y`, on the values at all words. -/
def circle : Words (besideModule a y) →ₗ[K] (a ⟶ tensorObj (oneCircle K d L) y) :=
  onWords _ fun W => Linear.rightComp K a (tensorHom (annulus K d W) (𝟙 y)) ∘ₗ
    (beside a y (wordObject W)).toLinearMap

theorem circle_incl (W : ClosedWord L) (x : (besideModule a y).obj (wordObject W)) :
    circle a y (incl _ W x) = beside a y _ x ≫ tensorHom (annulus K d W) (𝟙 y) :=
  onWords_incl _ _ W x

/-- A value moved to the target of a generator. -/
theorem circle_incl_wordHom (W : ClosedWord L) (x : (besideModule a y).obj (wordObject W)) :
    circle a y (incl _ W x) =
      beside a y _ ((besideModule a y).act (wordHom W) x) ≫ tensorHom (annulusGen K d W) (𝟙 y) := by
  rw [circle_incl, annulus, ← tensorHom_id_comp, ← Category.assoc, beside_act]

theorem permHom_placeHom (g : Disc L) (A C : List (L × L)) {X Y : List (L × L)}
    (e : X = (A ++ g.source) ++ C) (e' : (A ++ g.target) ++ C = Y) {Z : Open K d L}
    (θ : openObject Y ⟶ Z) :
    (permHom (IntervalPerm.ofEq e) ≫ placeHom g A C ≫ permHom (IntervalPerm.ofEq e')) ≫ θ =
      (g.weight : K) •
        (permHom ((IntervalPerm.ofEq e).trans (IntervalPerm.swapLast A g.source C)) ≫
          discHom g (A ++ C) ≫
            permHom ((IntervalPerm.swapLast A C g.target).trans (IntervalPerm.ofEq e')) ≫ θ) := by
  rw [← permHom_comp, ← permHom_comp, placeHom]
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul]

/-- **A unit off the first place is a unit of the generator**, up to an identification of the
intervals beside it. -/
theorem exists_unitHom_eq {W V : ClosedWord L} {p : ℕ} (h : p ≤ W.size) (hV : W.insertUnit p h = V)
    (j : Fin (CellList.unitCorners (ClosedWord.cornersEquiv L V).1).length)
    (hj : (CellList.unitSlot (ClosedWord.cornersEquiv L V).1 j).val = p) :
    ∃ (u : (wordObject W : Open K d L) ⟶ wordObject V)
      (φ : (wordObject W : Open K d L) ⟶
        unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)
      (ψ : unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j ⟶ wordObject W),
      ψ ≫ φ = 𝟙 _ ∧ (∀ (N : LeftModule.{u, u, u, u} K (Open K d L)) x,
        unitAt N p (incl N W x) = incl N V (N.act u x)) ∧
      u ≫ wordHom V = (((p : ℤ).negOnePow : ℤˣ) : ℤ) •
        (φ ≫ unitCellHom (oneCircle K d L) (ClosedWord.cornersEquiv L V) j) := by
  subst hV
  have hl := W.length_eq
  set A := arcs (W.1.take (p + 1)) with hAdef
  set C := arcs (W.1.drop p) with hCdef
  have hA : A.length = p := by
    rw [hAdef, length_arcs, List.length_take]; omega
  have hC : C.length = W.size - p := by
    rw [hCdef, length_arcs, List.length_drop]; omega
  set g : Disc L := .unit (W.1[p]'(by omega)) with hg
  have e : arcs W.1 = (A ++ g.source) ++ C :=
    (arcs_append_drop W.1 p (by omega)).symm.trans (congrArg (· ++ C) (List.append_nil A).symm)
  have e' : (A ++ g.target) ++ C = arcs (W.insertUnit p h).1 := W.arcs_insertUnit p h
  have ht : g.target.length = 1 := rfl
  obtain ⟨φ, ψ, hψ, hφ⟩ := exists_unitCellHom_eq (K := K) (d := d) (p := p)
    ((IntervalPerm.ofEq e).trans (IntervalPerm.swapLast A g.source C))
    ((IntervalPerm.swapLast A C g.target).trans (IntervalPerm.ofEq e'))
    (fun m hm => by
      simp only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swapLast,
        List.length_append, hA, hC, ht] at hm ⊢
      split_ifs <;> omega)
    (by
      simp only [IntervalPerm.dest_trans, IntervalPerm.dest_ofEq, IntervalPerm.dest_swapLast,
        List.length_append, hA, hC, ht]
      split_ifs <;> omega) j hj
  refine ⟨unitHom W p h, φ, ψ, hψ, fun N x => ?_, ?_⟩
  · rw [unitAt, onWords_incl, dif_pos h]
    rfl
  · have h₁ := permHom_placeHom (K := K) (d := d) g A C e e' (wordHom (W.insertUnit p h))
    rw [show (g.weight : K) = 1 from Int.cast_one, one_smul] at h₁
    exact (Preadditive.zsmul_comp _ _ _).trans (congrArg (_ • ·) (h₁.trans hφ.symm))

theorem map_unitCellHom_annulusGen (V : ClosedWord L)
    (j : Fin (CellList.unitCorners (ClosedWord.cornersEquiv L V).1).length) :
    (openInclusion K d L).map (unitCellHom (oneCircle K d L) (ClosedWord.cornersEquiv L V) j) ≫
      annulusGen K d V = 0 :=
  (homPresentation (oneCircle K d L)).act_unit (ClosedWord.cornersEquiv L V) j

/-- Units off the first place kill the annuli. -/
theorem degenerate_le_ker_circle :
    (wordBarUnits (besideModule a y)).degenerate ≤ LinearMap.ker (circle a y) := by
  refine iSup_le fun q => iSup₂_le fun p hp => ?_
  rw [Finset.mem_Icc] at hp
  rw [LinearMap.range_le_ker_iff]
  refine words_ext fun W x => ?_
  have hW : incl _ W x ∈ (wordBar (besideModule a y)).V W.size :=
    (comap_wordLength _ _).ge (incl_mem _ W x)
  rw [LinearMap.comp_apply, LinearMap.zero_apply]
  by_cases h : p ≤ W.size
  · rw [(wordBarUnits (besideModule a y)).unitFrom_apply hW h]
    have hV := W.size_insertUnit h
    obtain ⟨j, hj⟩ := exists_unit_index (W.insertUnit p h) hp.1 (by omega) (by
      rw [W.getElem?_insertUnit h, W.getElem?_insertUnit h, if_pos le_rfl, if_neg (by omega),
        Nat.add_sub_cancel])
    obtain ⟨u, φ, -, -, hu, hu'⟩ := exists_unitHom_eq (K := K) (d := d) h rfl j hj
    rw [show (wordBarUnits (besideModule a y)).unit = unitAt (besideModule a y) from rfl, hu,
      circle_incl_wordHom, ← LeftModule.act_comp, hu', LinearMap.map_smul_of_tower,
      LinearMap.smul_apply, map_zsmul, Preadditive.zsmul_comp, LeftModule.act_comp, beside_act,
      Category.assoc, tensorHom_id_comp, map_unitCellHom_annulusGen, map_zero, LinearMap.zero_apply,
      Limits.comp_zero, smul_zero]
  · rw [(wordBarUnits (besideModule a y)).unitFrom_eq_zero hW h, map_zero]

section Open

variable (a : Open K d L)

/-- **Every surface with an outgoing circle is cut into annuli and an open part.** -/
theorem circle_surjective :
    Function.Surjective (circle ((openInclusion K d L).obj a) y) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 fun x _ => ?_)
  have h := (pairingData (openSplitting K d L)).iSup_beside (b := oneCircle K d L) (y := y) a
    (Submodule.mem_top (x := x))
  refine (iSup_le fun w => ?_ : _ ≤ LinearMap.range (circle ((openInclusion K d L).obj a) y)) h
  obtain ⟨W, rfl⟩ := (ClosedWord.cornersEquiv L).surjective w
  rintro _ ⟨z, rfl⟩
  refine ⟨incl _ W ((besideModule ((openInclusion K d L).obj a) y).act (wordHomInv W)
    ((beside _ y _).symm z)), ?_⟩
  rw [circle_incl_wordHom, ← LeftModule.act_comp, wordHomInv_hom, LeftModule.act_id]
  rfl

/-- A value that comes from a unit of the generator comes from a unit off the first place. -/
theorem incl_act_unit_mem (N : LeftModule.{u, u, u, u} K (Open K d L)) (V : ClosedWord L)
    (j : Fin (CellList.unitCorners (ClosedWord.cornersEquiv L V).1).length)
    (x : N.obj (unitSource (oneCircle K d L) (ClosedWord.cornersEquiv L V) j)) :
    incl N V (N.act (wordHomInv V) (N.act (unitCellHom (oneCircle K d L)
      (ClosedWord.cornersEquiv L V) j) x)) ∈ (wordBarUnits N).degenerate := by
  obtain ⟨W, p, h, hp, hV, hj⟩ := exists_insertUnit_eq V j
  obtain ⟨u, φ, ψ, hψ, hu, hu'⟩ := exists_unitHom_eq (K := K) (d := d) h hV j hj
  have e : unitCellHom (oneCircle K d L) (ClosedWord.cornersEquiv L V) j =
      (((p : ℤ).negOnePow : ℤˣ) : ℤ) • (ψ ≫ u ≫ wordHom V) := by
    rw [hu', Preadditive.comp_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      one_smul, ← Category.assoc, hψ, Category.id_comp]
  rw [e, LinearMap.map_smul_of_tower, LinearMap.smul_apply, map_zsmul, map_zsmul, N.act_comp,
    N.act_comp, ← N.act_comp (wordHom V), wordHom_inv, N.act_id, ← hu]
  refine zsmul_mem (Submodule.mem_iSup_of_mem p ?_) _
  exact (wordBarUnits N).mem_filtered hp le_rfl h ((comap_wordLength N _).ge (incl_mem N W _))

/-- **Values with the same annuli** differ by units off the first place. -/
theorem ker_circle : LinearMap.ker (circle ((openInclusion K d L).obj a) y) =
    (wordBarUnits (besideModule ((openInclusion K d L).obj a) y)).degenerate := by
  classical
  refine le_antisymm (fun z hz => ?_) (degenerate_le_ker_circle _ y)
  let N := besideModule ((openInclusion K d L).obj a) y
  let F := homPresentation (K := K) (d := d) (L := L)
  let T (i : (F (oneCircle K d L)).Index) := (openInclusion K d L).obj a ⟶
    tensorObj ((openInclusion K d L).obj ((F (oneCircle K d L)).target i)) y
  let Θ : Words N →ₗ[K] ⨁ i, T i := onWords N fun W =>
    DirectSum.lof K _ T (ClosedWord.cornersEquiv L W) ∘ₗ
      (beside _ y (genTarget (oneCircle K d L) (ClosedWord.cornersEquiv L W))).toLinearMap ∘ₗ
        N.act (wordHom W)
  have hΘi : ∀ W x, Θ (incl N W x) = DirectSum.lof K _ T (ClosedWord.cornersEquiv L W)
      (beside _ y _ (N.act (wordHom W) x)) := fun W x => onWords_incl _ _ W x
  have hΘ : PairingData.besideEval F (oneCircle K d L) y a ∘ₗ Θ = circle _ y :=
    words_ext fun W x => by
      rw [LinearMap.comp_apply, hΘi, circle_incl_wordHom]
      exact DirectSum.toModule_lof _ _ _
  have h := (pairingData (openSplitting K d L)).mem_unitPart_of_besideEval_eq_zero
    (fun a a' => (bijective_map_openInclusion K d L a a').2) a (w := Θ z) (by
      rw [← LinearMap.comp_apply, hΘ]
      exact hz)
  have hz' : ∀ W, Θ z (ClosedWord.cornersEquiv L W) =
      beside _ y _ (N.act (wordHom W) (component N W z)) := fun W => by
    refine LinearMap.congr_fun (f := DirectSum.component K _ T (ClosedWord.cornersEquiv L W) ∘ₗ Θ)
      (g := (beside _ y _).toLinearMap ∘ₗ N.act (wordHom W) ∘ₗ component N W)
      (words_ext fun V x => ?_) z
    simp only [LinearMap.comp_apply]
    rw [hΘi]
    rcases eq_or_ne V W with rfl | hne
    · rw [component_incl_self]
      exact DirectSum.lof_apply (M := T) K _ _
    · rw [component_incl_of_ne N hne, map_zero, map_zero]
      exact DirectSum.of_eq_of_ne (β := T) _ _ _
        ((ClosedWord.cornersEquiv L).injective.ne hne.symm)
  have hsum : z = ∑ W ∈ DFinsupp.support z, incl N W (component N W z) :=
    (DirectSum.sum_support_of z).symm
  rw [hsum]
  refine sum_mem fun W _ => ?_
  have hW := h (ClosedWord.cornersEquiv L W)
  rw [hz'] at hW
  have key : ∀ v ∈ PairingData.unitPart (F := F) a y (ClosedWord.cornersEquiv L W),
      incl N W (N.act (wordHomInv W) ((beside _ y _).symm v)) ∈ (wordBarUnits N).degenerate := by
    intro v hv
    refine (iSup_le fun j => ?_ : PairingData.unitPart (F := F) a y (ClosedWord.cornersEquiv L W) ≤
      (wordBarUnits N).degenerate.comap (incl N W ∘ₗ N.act (wordHomInv W) ∘ₗ
        (beside _ y _).symm.toLinearMap)) hv
    rintro _ ⟨v, rfl⟩
    refine Eq.subst (motive := fun x => incl N W (N.act (wordHomInv W) x) ∈ _)
      ((N.act_comp (mergeCellHom _ _ j) (unitCellHom _ _ j) _).symm) (incl_act_unit_mem N W j _)
  have hfin := key _ hW
  rwa [LinearEquiv.symm_apply_apply, ← N.act_comp, wordHom_inv, N.act_id] at hfin

end Open

end ChainFactorization.CircleResolution
