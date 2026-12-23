import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.Lemmas.DerivedGeometry.DGHom.TopCellMaps
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyBaseChange
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse

/-!
# Flat base change of maps into bounded modules

Base change of maps of semifree modules induces on homotopy classes a map semilinear over
`H₀(A) → H₀(B)`.  For a flat map of connective algebras it is a base change when the source has
finitely many generators in each degree, bounded below, and the target has homology bounded above,
hence also when the source is homotopy equivalent to such a module, in particular when it is
coherent over a Noetherian algebra.

## Main definitions and results

* `DerivedGeometry.SemifreeModule.baseChangeHomHomology f P Q n`: the map on classes.
* `DerivedGeometry.SemifreeModule.isSemilinearBaseChange_homHomology_of_finite`: finitely many
  generators.
* `DerivedGeometry.SemifreeModule.isSemilinearBaseChange_homHomology`: finitely many in each
  degree.
* `DerivedGeometry.SemifreeModule.isSemilinearBaseChange_homHomology_of_coherent`: coherent
  modules.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.SemifreeModule

open DGModule

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} (f : A ⟶ B)
  {M' M : SemifreeModule A.obj} {P Q : SemifreeModule A.obj} {n : ℤ}

/-- Base change of cycles of maps, as an additive map. -/
noncomputable def homCyclesBaseChange (P Q : SemifreeModule A.obj) (n : ℤ) :
    homCycles P.toDGModule Q.toDGModule n →+
      homCycles (P.baseChange f.hom).toDGModule (Q.baseChange f.hom).toDGModule n :=
  AddMonoidHom.mk' (fun g => ⟨_, homBaseChange_mem_homCycles f.hom g.2⟩) fun g g' =>
    Subtype.ext (hom_ext_gen (φ := f.hom) (homBaseChange_mem (g + g').2.1)
      (add_mem (homBaseChange_mem g.2.1) (homBaseChange_mem g'.2.1)) fun i => by
      refine (homBaseChange_toBaseChange (g + g').2.1 _).trans ?_
      refine Eq.trans (map_add (Q.toBaseChange f.hom) _ _) ?_
      exact congrArg₂ (· + ·) (homBaseChange_toBaseChange g.2.1 _).symm
        (homBaseChange_toBaseChange g'.2.1 _).symm)

/-- Base change takes null-homotopic maps to null-homotopic maps. -/
theorem homBaseChange_mem_homBoundaries {g : P.toDGModule.carrier →+ Q.toDGModule.carrier}
    (hg : g ∈ homBoundaries P.toDGModule Q.toDGModule n) :
    homBaseChange (F := P) (G := Q) f.hom n g ∈
      homBoundaries (P.baseChange f.hom).toDGModule (Q.baseChange f.hom).toDGModule n := by
  obtain ⟨h, hh, e⟩ := AddSubgroup.mem_map.1 hg
  let H : (P.baseChange f.hom).toDGModule.carrier →+ (Q.baseChange f.hom).toDGModule.carrier :=
    homBaseChange (F := P) (G := Q) f.hom (n + 1) h
  have hH : H ∈ gradedHom (P.baseChange f.hom).toDGModule (Q.baseChange f.hom).toDGModule (n + 1) :=
    homBaseChange_mem (φ := f.hom) hh
  refine AddSubgroup.mem_map.2 ⟨H, hH, ?_⟩
  refine (homD_homBaseChange (φ := f.hom) hh).trans ?_
  rw [add_sub_cancel_right]
  exact congrArg (homBaseChange (F := P) (G := Q) f.hom n) e

/-- Base change of cycles of maps commutes with multiplication by cycles of degree zero. -/
theorem homCyclesBaseChange_scalarCycle (r : CommDGAlgCat.zeroCycles A)
    (g : homCycles P.toDGModule Q.toDGModule n) :
    (homCyclesBaseChange f P Q n ⟨(scalarCycle Q.toDGModule r).1.comp g.1,
      comp_mem_homCycles (add_zero n) (scalarCycle Q.toDGModule r).2 g.2⟩).1 =
      (scalarCycle (Q.baseChange f.hom).toDGModule (CommDGAlgCat.zeroCyclesMap f r)).1.comp
        (homCyclesBaseChange f P Q n g).1 := by
  have hc := comp_mem_homCycles (add_zero n) (scalarCycle Q.toDGModule r).2 g.2
  refine hom_ext_gen (φ := f.hom) (homBaseChange_mem hc.1) (comp_mem_homCycles (add_zero n)
    (scalarCycle _ _).2 (homBaseChange_mem_homCycles f.hom g.2)).1 fun i => ?_
  refine (homBaseChange_toBaseChange hc.1 _).trans ((Q.toBaseChange_smul f.hom r.1 _).trans ?_)
  exact congrArg (f.hom.toAlgHom r.1 • ·) (homBaseChange_toBaseChange g.2.1 _).symm

/-- **Base change on homotopy classes of maps.** -/
noncomputable def baseChangeHomHomology (P Q : SemifreeModule A.obj) (n : ℤ) :
    homHomology P.toDGModule Q.toDGModule n →ₛₗ[(CommDGAlgCat.zeroHomologyMap f).toRingHom]
      homHomology (P.baseChange f.hom).toDGModule (Q.baseChange f.hom).toDGModule n where
  toFun := QuotientAddGroup.map _ _ (homCyclesBaseChange f P Q n) fun g hg =>
    AddSubgroup.mem_comap.2 (AddSubgroup.mem_addSubgroupOf.2
      (homBaseChange_mem_homBoundaries f (AddSubgroup.mem_addSubgroupOf.1 hg)))
  map_add' := map_add _
  map_smul' r y := by
    obtain ⟨a, rfl⟩ : ∃ b, CommDGAlgCat.toZeroHomology A b = r := Ideal.Quotient.mk_surjective r
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (congrArg (QuotientAddGroup.map _ _ _ _) (mk_smul_homClass _ _ n a g)).trans ?_
    refine Eq.trans ?_ (mk_smul_homClass _ _ n (CommDGAlgCat.zeroCyclesMap f a) _).symm
    exact congrArg homClass (Subtype.ext (homCyclesBaseChange_scalarCycle f a g))

/-- Base change of classes is natural in the source. -/
theorem baseChangeHomHomology_precompClass (c : homCycles M'.toDGModule M.toDGModule 0)
    (y : homHomology M.toDGModule Q.toDGModule n) :
    precompClass (homCyclesBaseChange f M' M 0 c) n (baseChangeHomHomology f M Q n y) =
      baseChangeHomHomology f M' Q n (precompClass c n y) := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hc := comp_mem_homCycles (zero_add n) g.2 c.2
  show homClass ⟨_, comp_mem_homCycles (zero_add n) (homCyclesBaseChange f M Q n g).2
    (homCyclesBaseChange f M' M 0 c).2⟩ = homClass (homCyclesBaseChange f M' Q n ⟨_, hc⟩)
  refine congrArg homClass (Subtype.ext ?_)
  refine hom_ext_gen (φ := f.hom) (comp_mem_homCycles (zero_add n)
    (homCyclesBaseChange f M Q n g).2 (homCyclesBaseChange f M' M 0 c).2).1
    (homBaseChange_mem hc.1) fun i => ?_
  exact ((congrArg (homBaseChange (F := M) (G := Q) f.hom n g.1)
    (homBaseChange_toBaseChange c.2.1 _)).trans (homBaseChange_toBaseChange g.2.1 _)).trans
      (homBaseChange_toBaseChange hc.1 _).symm

/-- The base change of a map of generators, as a cycle of maps. -/
theorem homCyclesBaseChange_mapBasis (h : M'.basis → M.basis)
    (hdeg : ∀ i, M.degree (h i) = M'.degree i)
    (hδ : ∀ i, M.differential (h i) = Finsupp.mapDomain h (M'.differential i)) :
    homCyclesBaseChange f M' M 0 (toHomCycle (mapBasis h hdeg hδ)) =
      toHomCycle (baseChangeMapBasis h hdeg hδ f.hom) := by
  refine Subtype.ext ?_
  refine hom_ext_gen (φ := f.hom) (homCyclesBaseChange f M' M 0 _).2.1
    (toHomCycle (baseChangeMapBasis h hdeg hδ f.hom)).2.1 fun i => ?_
  refine (homBaseChange_toBaseChange (toHomCycle (mapBasis h hdeg hδ)).2.1 _).trans ?_
  exact ((congrArg (M.toBaseChange f.hom) (mapBasis_apply h hdeg hδ _)).trans
    (toBaseChange_mapDomain f.hom h _)).trans (baseChangeMapBasis_apply h hdeg hδ f.hom _).symm

/-- Base change of classes is natural along maps of generators. -/
theorem baseChangeHomHomology_mapBasis (h : M'.basis → M.basis)
    (hdeg : ∀ i, M.degree (h i) = M'.degree i)
    (hδ : ∀ i, M.differential (h i) = Finsupp.mapDomain h (M'.differential i))
    (y : homHomology M.toDGModule Q.toDGModule n) :
    precompClass (toHomCycle (baseChangeMapBasis h hdeg hδ f.hom)) n
        (baseChangeHomHomology f M Q n y) =
      baseChangeHomHomology f M' Q n (precompClass (toHomCycle (mapBasis h hdeg hδ)) n y) := by
  rw [← homCyclesBaseChange_mapBasis, baseChangeHomHomology_precompClass]

/-- Base change of classes commutes with evaluation. -/
theorem baseChangeHomHomology_evalClass {m l : ℤ} (z : P.toDGModule.cycles m)
    (z' : (P.baseChange f.hom).toDGModule.cycles m) (hz : z'.1 = P.toBaseChange f.hom z.1)
    (h : m + n = l) (y : homHomology P.toDGModule Q.toDGModule n) :
    evalClass z' h (baseChangeHomHomology f P Q n y) =
      baseChangeHomology f Q l (evalClass z h y) := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine congrArg QuotientAddGroup.mk ?_
  refine Subtype.ext ?_
  exact (congrArg (homBaseChange (F := P) (G := Q) f.hom n g.1) hz).trans
      (homBaseChange_toBaseChange g.2.1 _)

/-- Base change of classes commutes with the maps from the homology at a cell on top. -/
theorem baseChangeHomHomology_cellClass (T : TopCell M' M)
    (c : Q.toDGModule.homology (M.degree T.cell + n)) :
    (T.baseChange f.hom).cellClass n (baseChangeHomology f Q (M.degree T.cell + n) c) =
      baseChangeHomHomology f M Q n (T.cellClass n c) := by
  classical
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨F, hF, hFv, hFc⟩ := T.exists_cellClass_eq v
  obtain ⟨F', hF', hFv', hFc'⟩ := (T.baseChange f.hom).exists_cellClass_eq
    (cyclesMapAlong f (toBaseChangeHom f.hom Q) (M.degree T.cell + n) v)
  refine hFc'.symm.trans (Eq.trans ?_ (congrArg _ hFc))
  refine congrArg homClass (Subtype.ext ?_ : F' = homCyclesBaseChange f M Q n F)
  refine hom_ext_gen (φ := f.hom) F'.2.1 (homBaseChange_mem F.2.1) fun i => ?_
  refine Eq.trans ?_ (homBaseChange_toBaseChange F.2.1 _).symm
  refine (congrArg F'.1 (toBaseChange_gen f.hom i)).trans ?_
  rcases eq_or_ne i T.cell with rfl | hi
  · exact hFv'.trans (congrArg (Q.toBaseChange f.hom) hFv).symm
  · obtain ⟨j, rfl⟩ := (T.range_incl i).2 hi
    refine ((comp_mapBasis_gen (T.baseChange f.hom).incl _ (T.baseChange f.hom).differential_incl
      F'.1 j).symm.trans (DFunLike.congr_fun hF' _)).trans ?_
    refine ((congrArg (Q.toBaseChange f.hom) ?_).trans (map_zero _)).symm
    exact (comp_mapBasis_gen T.incl _ T.differential_incl F.1 j).symm.trans
      (DFunLike.congr_fun hF _)

/-- Base change keeps the compatibility of a map of generators with the differentials. -/
theorem differential_baseChangeMap (h : M'.basis → M.basis)
    (hδ : ∀ i, M.differential (h i) = Finsupp.mapDomain h (M'.differential i))
    (i : (M'.baseChange f.hom).basis) :
    (M.baseChange f.hom).differential (h i) =
      Finsupp.mapDomain h ((M'.baseChange f.hom).differential i) :=
  (congrArg (fun v : M.basis →₀ A.obj.carrier => v.mapRange f.hom.toAlgHom (map_zero _))
    (hδ i)).trans (Finsupp.mapDomain_mapRange _ _ _ _ (map_add f.hom.toAlgHom)).symm

variable {f} (hf : CommDGAlgCat.IsFlatMap f)
include hf

/-- The homology of a flat base change vanishes where that of the module does. -/
theorem homologyVanishes_baseChange_of_flat {m : ℤ} (hQ : Q.toDGModule.HomologyVanishes m) :
    (Q.baseChange f.hom).toDGModule.HomologyVanishes m := by
  let := (CommDGAlgCat.zeroHomologyMap f).toRingHom.toAlgebra
  intro z hz
  obtain ⟨t, ht⟩ := ((LinearMap.isSemilinearBaseChange_iff _).1
    (isSemilinearBaseChange_baseChangeHomology hf Q m)).2 (QuotientAddGroup.mk ⟨z, hz⟩)
  have : Subsingleton (Q.toDGModule.homology m) := subsingleton_of_forall_eq 0 fun c => by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (QuotientAddGroup.eq_zero_iff x).2 (hQ x.2)
  have h0 : t = 0 := Subsingleton.elim _ _
  rw [h0, map_zero] at ht
  exact AddSubgroup.mem_addSubgroupOf.1 ((QuotientAddGroup.eq_zero_iff _).1 ht.symm)

/-- Flat base change of maps passes from a module to the one with a cell more. -/
theorem isSemilinearBaseChange_homHomology_of_topCell (T : TopCell M' M)
    (h' : ∀ n, (baseChangeHomHomology f M' Q n).IsSemilinearBaseChange) (n : ℤ) :
    (baseChangeHomHomology f M Q n).IsSemilinearBaseChange := by
  have h₁ : M.degree T.cell - 1 + (n + 1) = M.degree T.cell + n := by ring
  exact LinearMap.isSemilinearBaseChange_of_exact hf.flat_zeroHomologyMap
    (f₁ := evalClass T.cellCycle h₁) (f₂ := T.cellClass n)
    (f₃ := precompClass (toHomCycle T.inclHom) n) (f₄ := evalClass T.cellCycle rfl)
    (h₁ := evalClass (T.baseChange f.hom).cellCycle h₁) (h₂ := (T.baseChange f.hom).cellClass n)
    (h₃ := precompClass (toHomCycle (T.baseChange f.hom).inclHom) n)
    (h₄ := evalClass (T.baseChange f.hom).cellCycle rfl)
    (baseChangeHomHomology_evalClass f T.cellCycle _ rfl h₁)
    (baseChangeHomHomology_cellClass f T)
    (baseChangeHomHomology_mapBasis f T.incl T.degree_incl T.differential_incl)
    (baseChangeHomHomology_evalClass f T.cellCycle _ rfl rfl)
    (T.exact_eval_cellClass n h₁) (T.exact_cellClass_restrict n) (T.exact_restrict_eval n rfl)
    ((T.baseChange f.hom).exact_eval_cellClass n h₁)
    ((T.baseChange f.hom).exact_cellClass_restrict n)
    ((T.baseChange f.hom).exact_restrict_eval n rfl)
    (h' (n + 1)) (isSemilinearBaseChange_baseChangeHomology hf Q _) (h' n)
    (isSemilinearBaseChange_baseChangeHomology hf Q _)

/-- **Flat base change of maps out of finitely many generators.** -/
theorem isSemilinearBaseChange_homHomology_of_finite [Finite P.basis] (n : ℤ) :
    (baseChangeHomHomology f P Q n).IsSemilinearBaseChange := by
  classical
  induction hc : Nat.card P.basis generalizing P n with
  | zero =>
    have : IsEmpty P.basis :=
      (Nat.card_eq_zero.1 hc).resolve_right (not_infinite_iff_finite.2 ‹Finite P.basis›)
    have : IsEmpty (P.baseChange f.hom).basis := ‹IsEmpty P.basis›
    have : Subsingleton (homHomology P.toDGModule Q.toDGModule n) :=
      subsingleton_of_forall_eq 0 fun x => by
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
          apply_congr g.2.1 (zero_mem _) x fun j _ => isEmptyElim j))
    have : Subsingleton (homHomology (P.baseChange f.hom).toDGModule
        (Q.baseChange f.hom).toDGModule n) :=
      subsingleton_of_forall_eq 0 fun x => by
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
        exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
          apply_congr g.2.1 (zero_mem _) x fun j _ => isEmptyElim j))
    exact LinearMap.isSemilinearBaseChange_of_subsingleton _
  | succ c ih =>
    have : Nonempty P.basis := (Nat.card_pos_iff.1 (by omega)).1
    obtain ⟨i₀, hmax⟩ := Finite.exists_max P.rank
    have hS : P.IsCellClosed {i₀}ᶜ := fun i j _ h (e : j = i₀) =>
      (P.rank_lt i j h).not_ge (e ▸ hmax i)
    have : Finite (P.cellSub _ hS).basis := inferInstanceAs (Finite ({i₀}ᶜ : Set P.basis))
    have hsupp : ∀ j, P.differential i₀ j ≠ 0 → j ∈ ({i₀}ᶜ : Set P.basis) := fun j h e =>
      lt_irrefl _ ((show j = i₀ from e) ▸ P.rank_lt i₀ j h)
    let T : TopCell (P.cellSub _ hS) P :=
      { incl := cellVal hS
        incl_injective := Subtype.val_injective
        cell := i₀
        range_incl := fun l => by
          rw [show cellVal hS = Subtype.val from rfl, Subtype.range_coe]
          exact Iff.rfl
        degree_incl := fun _ => rfl
        differential_incl := differential_cellVal hS
        boundary := (P.differential i₀).subtypeDomain (· ∈ ({i₀}ᶜ : Set P.basis))
        mapDomain_boundary := mapDomain_subtypeDomain_of_support hsupp }
    refine isSemilinearBaseChange_homHomology_of_topCell hf T (fun m => ih m ?_) n
    change ({i₀}ᶜ : Set P.basis).ncard = c
    rw [Set.ncard_compl, Set.ncard_singleton, hc]
    rfl

variable (hA : ∀ e < 0, A.obj.deg e = ⊥) (hB : ∀ e < 0, B.obj.deg e = ⊥) {a b : ℤ}
  (hQ : ∀ m, b < m → Q.toDGModule.HomologyVanishes m)
include hA hB hQ

/-- **Flat base change of maps.**  The source has finitely many generators in each degree and none
below some degree, the target has homology bounded above. -/
theorem isSemilinearBaseChange_homHomology (hfin : ∀ q, {i | P.degree i = q}.Finite)
    (hlow : ∀ i, a ≤ P.degree i) (n : ℤ) :
    (baseChangeHomHomology f P Q n).IsSemilinearBaseChange := by
  let S : Set P.basis := {i | P.degree i ≤ b + 1 - n}
  have hS : P.IsCellClosed S := fun i j (hi : P.degree i ≤ b + 1 - n) h => by
    have := degree_lt_of_differential hA h
    show P.degree j ≤ b + 1 - n
    omega
  have : Finite (P.cellSub S hS).basis :=
    (((Set.finite_Icc a (b + 1 - n)).biUnion fun q _ => hfin q).subset
      fun i (hi : P.degree i ≤ b + 1 - n) =>
      Set.mem_biUnion (x := P.degree i) ⟨hlow i, hi⟩ rfl).to_subtype
  have hout : ∀ i, i ∉ Set.range (cellVal hS) → b + 1 - n < P.degree i := fun i hi =>
    not_le.1 fun h => hi ⟨(⟨i, h⟩ : S), rfl⟩
  let e := LinearEquiv.ofBijective _ (bijective_precompClass_mapBasis (W := Q.toDGModule)
    (cellVal hS) (fun _ => rfl) (differential_cellVal hS) hA hQ Subtype.val_injective hout)
  let e' := LinearEquiv.ofBijective _ (bijective_precompClass_mapBasis
    (M' := (P.cellSub S hS).baseChange f.hom) (M := P.baseChange f.hom)
    (W := (Q.baseChange f.hom).toDGModule) (cellVal hS) (fun _ => rfl)
    (differential_baseChangeMap f (cellVal hS) (differential_cellVal hS)) hB
    (fun m hm => homologyVanishes_baseChange_of_flat hf (hQ m hm)) Subtype.val_injective hout)
  refine (isSemilinearBaseChange_homHomology_of_finite (P := P.cellSub S hS) hf n).of_equiv
    _ (RingHom.id _) (RingHom.id _) e.symm.toAddMonoidHom e'.symm.toAddMonoidHom
    Function.surjective_id e.symm.surjective e'.symm.bijective (fun _ => rfl)
    (fun r m => map_smul e.symm r m) (fun s x => map_smul e'.symm s x) fun m => ?_
  refine e'.symm_apply_eq.2 ?_
  refine Eq.trans ?_ (baseChangeHomHomology_mapBasis f (cellVal hS) (fun _ => rfl)
    (differential_cellVal hS) (e.symm m)).symm
  exact congrArg _ (e.apply_symm_apply m).symm

/-- Flat base change of maps transfers along homotopy equivalences of the source. -/
theorem isSemilinearBaseChange_homHomology_of_resolution {F : SemifreeModule A.obj}
    (hfin : ∀ q, {i | F.degree i = q}.Finite) (hlow : ∀ i, a ≤ F.degree i)
    {p : F.toDGModule ⟶ P.toDGModule} (hp : quasiIsomorphisms A.obj p) (n : ℤ) :
    (baseChangeHomHomology f P Q n).IsSemilinearBaseChange := by
  obtain ⟨g, ⟨h₁, hh₁, e₁⟩, h₂, hh₂, e₂⟩ := exists_homotopy_inverse hp
  have hhom : ∀ {M N : SemifreeModule A.obj} (u : M.toDGModule ⟶ N.toDGModule)
      (v : N.toDGModule ⟶ M.toDGModule) (h : M.toDGModule.carrier →+ M.toDGModule.carrier),
      h ∈ gradedHom M.toDGModule M.toDGModule 1 →
      (∀ x, (u ≫ v).toLinearMap x - x = M.toDGModule.d (h x) + h (M.toDGModule.d x)) →
      AddMonoidHom.id _ - (toHomCycle v).1.comp (toHomCycle u).1 ∈
          homBoundaries M.toDGModule M.toDGModule 0 ∧
        AddMonoidHom.id _ - (homCyclesBaseChange f N M 0 (toHomCycle v)).1.comp
            (homCyclesBaseChange f M N 0 (toHomCycle u)).1 ∈
          homBoundaries (M.baseChange f.hom).toDGModule (M.baseChange f.hom).toDGModule 0 := by
    intro M N u v h hh e
    have hd : homD M.toDGModule M.toDGModule 1 h =
        (toHomCycle v).1.comp (toHomCycle u).1 - AddMonoidHom.id _ := AddMonoidHom.ext fun x => by
      rw [homD_apply, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul,
        sub_neg_eq_add]
      exact (e x).symm
    refine ⟨?_, ?_⟩ <;> rw [← neg_sub] <;> refine neg_mem ?_
    · exact ⟨h, hh, hd⟩
    · exact ⟨homBaseChange (F := M) (G := M) f.hom 1 h, homBaseChange_mem hh,
        AddMonoidHom.ext fun x =>
          (homBaseChange_comp_sub_id f.hom (toHomCycle v).2 hh hd x).symm⟩
  obtain ⟨hF, hF'⟩ := hhom p g h₁ hh₁ e₁
  obtain ⟨hP, hP'⟩ := hhom g p h₂ hh₂ e₂
  let e := LinearEquiv.ofBijective (precompClass (N := Q.toDGModule) (toHomCycle p) n)
    ⟨injective_precompClass (i := toHomCycle g) (r := toHomCycle p) hP n,
      Function.RightInverse.surjective (g := precompClass (toHomCycle g) n)
        (precompClass_precompClass hF n)⟩
  let p' := homCyclesBaseChange f F P 0 (toHomCycle p)
  let g' := homCyclesBaseChange f P F 0 (toHomCycle g)
  let e' := LinearEquiv.ofBijective (precompClass (N := (Q.baseChange f.hom).toDGModule) p' n)
    ⟨injective_precompClass (i := g') (r := p') hP' n,
      Function.RightInverse.surjective (g := precompClass g' n)
        (precompClass_precompClass hF' n)⟩
  refine (isSemilinearBaseChange_homHomology hf hA hB hQ hfin hlow n).of_equiv
    _ (RingHom.id _) (RingHom.id _) e.symm.toAddMonoidHom e'.symm.toAddMonoidHom
    Function.surjective_id e.symm.surjective e'.symm.bijective (fun _ => rfl)
    (fun r m => map_smul e.symm r m) (fun s x => map_smul e'.symm s x) fun m => ?_
  refine e'.symm_apply_eq.2 ?_
  refine Eq.trans ?_ (baseChangeHomHomology_precompClass f (toHomCycle p) (e.symm m)).symm
  exact congrArg _ (e.apply_symm_apply m).symm

/-- **Flat base change of maps out of coherent modules.**  Over a connective algebra with
Noetherian `H₀` and finitely generated homology, the source may be any semifree module with
finitely generated homology bounded below. -/
theorem isSemilinearBaseChange_homHomology_of_coherent
    [IsNoetherianRing (CommDGAlgCat.zeroHomology A)]
    (hfinA : ∀ m, (DGModule.self A.obj).HasFiniteHomology m)
    (hlowP : ∀ m < a, P.toDGModule.HomologyVanishes m)
    (hP : ∀ m, P.toDGModule.HasFiniteHomology m) (n : ℤ) :
    (baseChangeHomHomology f P Q n).IsSemilinearBaseChange := by
  obtain ⟨F, hfin, hlow, q, hq, hiso⟩ :=
    exists_finiteCells_resolution hA hfinA P.toDGModule hlowP hP
  obtain ⟨p, hp⟩ := exists_toHomCycle hq.1 hq.2
  refine isSemilinearBaseChange_homHomology_of_resolution hf hA hB hQ hfin hlow (p := p) ?_ n
  intro m
  refine ⟨fun y hy => ?_, fun x hx hb => (hiso m).2 x hx (hp x ▸ hb)⟩
  obtain ⟨x, hx, e⟩ := (hiso m).1 y hy
  exact ⟨x, hx, (hp x).symm ▸ QuotientAddGroup.eq_iff_sub_mem.1 e⟩

end DerivedGeometry.SemifreeModule
