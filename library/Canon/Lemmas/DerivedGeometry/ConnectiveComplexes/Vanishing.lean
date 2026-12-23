import Canon.Lemmas.DerivedGeometry.DGModule.CellPushout
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# Vanishing homology of sums and of pushouts along inclusions of cells

A direct sum of semifree modules has no homology in a degree where the summands have none.  A
pushout of `M` and `K` along an inclusion of the cells of `L` in those of `K` has none in degree
`n` when `M` and `K` have none in degree `n` and `L` has none in degree `n - 1`.

## Main results

* `DerivedGeometry.SemifreeModule.homologyVanishes_sigma`;
* `DerivedGeometry.SemifreeModule.homologyVanishes_cellPushout`.
-/

universe u v

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- A direct sum has no homology in a degree where the summands have none. -/
theorem homologyVanishes_sigma {J : Type u} (X : J → SemifreeModule A) {n : ℤ}
    (hX : ∀ j, (X j).toDGModule.HomologyVanishes n) :
    (sigma X).toDGModule.HomologyVanishes n := by
  classical
  have hinj : ∀ j : J, Function.Injective (@Sigma.mk J (fun j => (X j).basis) j) :=
    fun _ => sigma_mk_injective
  intro x hx
  let x₀ : (Σ j, (X j).basis) →₀ A.carrier := x
  let part : ∀ j, (X j).basis →₀ A.carrier := fun j =>
    x₀.comapDomain (@Sigma.mk J (fun j => (X j).basis) j) (hinj j).injOn
  let S := x₀.support.image Sigma.fst
  let mk := fun j => @Sigma.mk J (fun j => (X j).basis) j
  have hincl : ∀ j (z : (X j).basis →₀ A.carrier),
      (sigmaIncl X j).toLinearMap z = Finsupp.mapDomain (mk j) z := fun j z =>
    mapBasis_apply (M := X j) (M' := sigma X) _ _ _ z
  have hcoord : ∀ (g : ∀ j, (X j).basis →₀ A.carrier) (j₀ : J) (i : (X j₀).basis),
      (∑ j ∈ S, Finsupp.mapDomain (mk j) (g j)) (mk j₀ i) = if j₀ ∈ S then g j₀ i else 0 := by
    intro g j₀ i
    rw [Finsupp.finsetSum_apply]
    have hne : ∀ j ∈ S, j ≠ j₀ → Finsupp.mapDomain (mk j) (g j) (mk j₀ i) = 0 := fun j _ hj => by
      refine Finsupp.mapDomain_of_notMem_range _ _ ?_
      rintro ⟨a, ha⟩
      exact hj (congrArg Sigma.fst ha)
    split_ifs with hj₀
    · rw [Finset.sum_eq_single_of_mem j₀ hj₀ hne]
      exact Finsupp.mapDomain_apply (hinj j₀) _ i
    · exact Finset.sum_eq_zero fun j hj => hne j hj (fun e => hj₀ (e ▸ hj))
  have hx₀ : x₀ = ∑ j ∈ S, Finsupp.mapDomain (mk j) (part j) := by
    refine Finsupp.ext fun q => ?_
    obtain ⟨j₀, i⟩ := q
    rw [hcoord part j₀ i]
    split_ifs with hj₀
    · rfl
    · exact Finsupp.notMem_support_iff.1 fun hm => hj₀ (Finset.mem_image.2 ⟨_, hm, rfl⟩)
  have hsum : x = ∑ j ∈ S, (sigmaIncl X j).toLinearMap (part j) :=
    hx₀.trans (Finset.sum_congr rfl fun j _ => (hincl j (part j)).symm)
  have hd : ∀ j ∈ S, (X j).toDGModule.d (part j) = 0 := fun j hj => by
    have h0 : (sigma X).toDGModule.d x = 0 := hx.2
    rw [hsum, map_sum] at h0
    have h1 : ∑ j ∈ S, Finsupp.mapDomain (mk j) ((X j).toDGModule.d (part j)) =
        (0 : (Σ j, (X j).basis) →₀ A.carrier) :=
      (Finset.sum_congr rfl fun j _ =>
        ((hincl j _).symm.trans ((sigmaIncl X j).map_d (part j)))).trans h0
    refine Finsupp.ext fun i => ?_
    have := (hcoord (fun j => (X j).toDGModule.d (part j)) j i).symm.trans
      (congrArg (· (mk j i)) h1)
    rwa [if_pos hj] at this
  rw [hsum]
  exact sum_mem fun j hj => DGModule.map_mem_boundaries (sigmaIncl X j)
    (hX j ⟨fun i => hx.1 ⟨j, i⟩, hd j hj⟩)

variable {L K M : SemifreeModule A} (h : L.basis → K.basis) (hinj : Function.Injective h)
  (hdeg : ∀ i, K.degree (h i) = L.degree i)
  (hδ : ∀ i, K.differential (h i) = Finsupp.mapDomain h (L.differential i))
  (f : L.toDGModule ⟶ M.toDGModule)

include hinj in
/-- The coefficient in the pushout at a generator outside `L` of the image of a combination. -/
theorem linearCombination_cellPushoutValue_inr (z : K.basis →₀ A.carrier)
    (p : {q : K.basis // q ∉ Set.range h}) :
    Finsupp.linearCombination A.carrier (cellPushoutValue h f) z (.inr p) = z p.1 := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp [hz, hw]
  | single q a =>
    rw [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with e
    · subst e
      rw [cellPushoutValue_of_notMem, Finsupp.single_eq_same, mul_one]
    · by_contra hne
      exact e (cellPushoutValue_inr_eq_zero h hinj f q p (right_ne_zero_of_mul hne))

/-- A pushout along an inclusion of cells has no homology in degree `n` when the two modules have
none there and the module of the cells has none in degree `n - 1`. -/
theorem homologyVanishes_cellPushout {n : ℤ} (hM : M.toDGModule.HomologyVanishes n)
    (hK : K.toDGModule.HomologyVanishes n) (hL : L.toDGModule.HomologyVanishes (n - 1)) :
    (cellPushout h hinj hdeg hδ f).toDGModule.HomologyVanishes n := by
  classical
  intro x hx
  let inl := cellPushoutInl h hinj hdeg hδ f
  let inr := cellPushoutInr h hinj hdeg hδ f
  let x₀ : CellPushoutBasis h f →₀ A.carrier := x
  let a : M.basis →₀ A.carrier := x₀.comapDomain Sum.inl Sum.inl_injective.injOn
  let b : K.basis →₀ A.carrier :=
    Finsupp.mapDomain Subtype.val (x₀.comapDomain Sum.inr Sum.inr_injective.injOn)
  have hinr : ∀ (z : K.basis →₀ A.carrier) (p : {q : K.basis // q ∉ Set.range h}),
      (show CellPushoutBasis h f →₀ A.carrier from inr.toLinearMap z) (.inr p) = z p.1 :=
    linearCombination_cellPushoutValue_inr h hinj f
  have hbp : ∀ p : {q : K.basis // q ∉ Set.range h}, b p.1 = x₀ (.inr p) := fun p =>
    Finsupp.mapDomain_apply Subtype.val_injective _ p
  have hbl : ∀ l, b (h l) = 0 := fun l =>
    Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ => q.2 ⟨l, hq.symm⟩
  -- the two parts of the cycle
  have hbinl : ∀ (z : M.basis →₀ A.carrier) p,
      (show CellPushoutBasis h f →₀ A.carrier from inl.toLinearMap z) (.inr p) = 0 := fun z p => by
    refine (congrArg (fun w : CellPushoutBasis h f →₀ A.carrier => w (.inr p))
      (mapBasis_apply (M := M) (M' := cellPushout h hinj hdeg hδ f) _ _ _ z)).trans ?_
    exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have hval : Finsupp.linearCombination A.carrier (cellPushoutValue h f) b =
      Finsupp.mapDomain Sum.inr (x₀.comapDomain Sum.inr Sum.inr_injective.injOn) := by
    refine (Finsupp.linearCombination_mapDomain _ _ _).trans ?_
    induction (x₀.comapDomain Sum.inr Sum.inr_injective.injOn) using Finsupp.induction_linear with
    | zero => exact (map_zero _).trans Finsupp.mapDomain_zero.symm
    | add z w hz hw =>
      exact (map_add _ z w).trans
        ((congrArg₂ (· + ·) hz hw).trans Finsupp.mapDomain_add.symm)
    | single q c =>
      rw [Finsupp.linearCombination_single, Function.comp_apply, cellPushoutValue_of_notMem,
        Finsupp.mapDomain_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hx₀ : x₀ = Finsupp.mapDomain Sum.inl a +
      Finsupp.mapDomain Sum.inr (x₀.comapDomain Sum.inr Sum.inr_injective.injOn) := by
    refine Finsupp.ext fun q => Eq.symm ((Finsupp.add_apply _ _ _).trans ?_)
    rcases q with j | p
    · rw [Finsupp.mapDomain_apply Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
      rfl
    · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp),
        Finsupp.mapDomain_apply Sum.inr_injective, zero_add]
      rfl
  have hab : x = inl.toLinearMap a + inr.toLinearMap b :=
    hx₀.trans (congrArg₂ (· + ·)
      (mapBasis_apply (M := M) (M' := cellPushout h hinj hdeg hδ f) _ _ _ a).symm hval.symm)
  have ha : a ∈ M.toDGModule.deg n := fun j => hx.1 (.inl j)
  have hb : b ∈ K.toDGModule.deg n := fun q => by
    by_cases hq : q ∈ Set.range h
    · obtain ⟨l, rfl⟩ := hq
      rw [hbl]
      exact zero_mem _
    · exact (hbp ⟨q, hq⟩).symm ▸ hx.1 (.inr ⟨q, hq⟩)
  have hzero : inl.toLinearMap (M.toDGModule.d a) + inr.toLinearMap (K.toDGModule.d b) = 0 := by
    exact (congrArg₂ (· + ·) (inl.map_d a) (inr.map_d b)).trans
      ((map_add _ _ _).symm.trans ((congrArg _ hab.symm).trans hx.2))
  -- the differential of the part in `K` comes from `L`
  let db : K.basis →₀ A.carrier := K.toDGModule.d b
  let l : L.basis →₀ A.carrier := db.comapDomain h hinj.injOn
  have hl : Finsupp.mapDomain h l = db := by
    refine Finsupp.ext fun q => ?_
    by_cases hq : q ∈ Set.range h
    · obtain ⟨i, rfl⟩ := hq
      exact Finsupp.mapDomain_apply hinj _ i
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hq]
      have := congrArg (fun z : CellPushoutBasis h f →₀ A.carrier => z (.inr ⟨q, hq⟩)) hzero
      refine (Eq.trans ?_ this).symm
      exact ((Finsupp.add_apply _ _ _).trans
        ((congrArg₂ (· + ·) (hbinl _ ⟨q, hq⟩) (hinr _ ⟨q, hq⟩)).trans (zero_add _))).symm
  have hw : ∀ z : L.basis →₀ A.carrier,
      inr.toLinearMap (Finsupp.mapDomain h z) = inl.toLinearMap (f.toLinearMap z) := fun z =>
    (congrArg inr.toLinearMap (mapBasis_apply h hdeg hδ z)).symm.trans
      (congrArg (fun φ : L.toDGModule ⟶ _ => φ.toLinearMap z) (cellPushout_w h hinj hdeg hδ f)).symm
  have hinl : Function.Injective inl.toLinearMap := fun z w e => Finsupp.mapDomain_injective
    Sum.inl_injective ((mapBasis_apply _ _ _ z).symm.trans (e.trans (mapBasis_apply _ _ _ w)))
  have hdb : db ∈ K.toDGModule.deg (n - 1) := K.toDGModule.d_mem hb
  have hlc : l ∈ L.toDGModule.cycles (n - 1) := by
    refine ⟨fun i => ?_, Finsupp.mapDomain_injective hinj ?_⟩
    · have := hdb (h i)
      rw [hdeg] at this
      exact this
    · refine ((mapBasis_apply h hdeg hδ _).symm.trans
        (((mapBasis h hdeg hδ).map_d l).trans ?_)).trans Finsupp.mapDomain_zero.symm
      rw [mapBasis_apply, hl]
      exact K.toDGModule.d_d b
  obtain ⟨l', hl', hdl⟩ := hL hlc
  rw [show n - 1 + 1 = n by ring] at hl'
  have hda : M.toDGModule.d a + f.toLinearMap l = 0 := hinl (by
    rw [map_add, map_zero, ← hw, hl]
    exact hzero)
  let aC : M.toDGModule.carrier := a
  let bC : K.toDGModule.carrier := b
  let lK : K.toDGModule.carrier := (mapBasis h hdeg hδ).toLinearMap l'
  have ha' : aC + f.toLinearMap l' ∈ M.toDGModule.cycles n := by
    refine ⟨(M.toDGModule.deg n).add_mem ha (f.map_mem hl'), ?_⟩
    show M.toDGModule.d _ = 0
    exact (map_add _ _ _).trans
      ((congrArg (M.toDGModule.d aC + ·) ((f.map_d _).symm.trans (congrArg _ hdl))).trans hda)
  have hb' : bC - lK ∈ K.toDGModule.cycles n := by
    refine ⟨(K.toDGModule.deg n).sub_mem hb ((mapBasis h hdeg hδ).map_mem hl'), ?_⟩
    show K.toDGModule.d _ = 0
    refine (map_sub _ _ _).trans (sub_eq_zero.2 ?_)
    exact (hl.symm.trans ((mapBasis_apply h hdeg hδ l).symm.trans
      ((congrArg _ hdl.symm).trans ((mapBasis h hdeg hδ).map_d l'))) :)
  have hw' : inr.toLinearMap lK = inl.toLinearMap (f.toLinearMap l') :=
    congrArg (fun φ : L.toDGModule ⟶ _ => φ.toLinearMap l') (cellPushout_w h hinj hdeg hδ f).symm
  have hsplit : x = inl.toLinearMap (aC + f.toLinearMap l') + inr.toLinearMap (bC - lK) := by
    rw [map_add, map_sub, hw']
    exact hab.trans (show inl.toLinearMap aC + inr.toLinearMap bC = _ by abel)
  rw [hsplit]
  exact add_mem (DGModule.map_mem_boundaries inl (hM ha'))
    (DGModule.map_mem_boundaries inr (hK hb'))

end DerivedGeometry.SemifreeModule
