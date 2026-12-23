import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.DG.TupleSimplices
import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Canon.Lemmas.DerivedGeometry.DGModule.ZeroInput

/-!
# Shifted copies of an algebra, without products

For a semifree algebra `R` the tuple `(R[m], …, R[m])` consists of free modules on one generator of
degree `m`.  Along a map of algebras and a pointed map of positions there is a map of these tuples,
at every level of the forms, that keeps the generator at a position with one input and is zero at
the others.  These maps compose as long as every position has an input.

## Main definitions and results

* `DerivedGeometry.exists_multilinearMap_single`: multilinear maps out of modules that are free on
  cycles;
* `ComplementaryLemmas.Shifted.tuple m R p`: the tuple;
* `ComplementaryLemmas.Shifted.levelHom m σ γ`: the map, with `toFun_levelHom`;
* `ComplementaryLemmas.Shifted.levelHom_comp`: it composes.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry DerivedGeometry.Koszul InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k} {p : ℕ}
  {M : Fin p → SemifreeModule A.obj} {S : Finset (Fin p)} {N : DGModule B.obj}

/-- There is a multilinear map out of modules that are free on cycles of degree `m` that sends the
generators to a given cycle if there is one input, and to zero otherwise. -/
theorem exists_multilinearMap_single (φ : A.obj ⟶ B.obj) (S : Finset (Fin p)) {m : ℤ}
    (hM : ∀ a i, (M a).degree i = m) (hM' : ∀ a i, (M a).differential i = 0) {c : N.carrier}
    (hc : c ∈ N.deg m) (hd : N.d c = 0) :
    ∃ g : MultilinearMap φ (fun a => (M a).toDGModule) S N, ∀ i : Gens M S,
      g.toFun (genTuple i) = if S.card = 1 then c else 0 := by
  refine exists_multilinearMap φ S N _ (fun i => ?_) fun f hf _ i =>
    Eq.trans ?_ (Finset.sum_eq_zero fun a ha => ?_).symm
  · split_ifs with h
    · rwa [Finset.sum_congr rfl fun a _ => hM a.1 (i a), Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, h, one_smul]
    · exact zero_mem _
  · split_ifs
    exacts [hd, map_zero _]
  · refine (congrArg _ ?_).trans (smul_zero _)
    have hb : (genTuple i a).boundary = ⟨(genTuple i a).degree - 1, 0, zero_mem _⟩ := by
      refine DGModule.Homog.ext rfl ?_
      change (M a).toDGModule.d _ = 0
      rw [genTuple_of_mem i ha, SemifreeModule.d_gen, hM']
      rfl
    rw [hb]
    have h := hf.map_add ha (genTuple i) (n := (genTuple i a).degree - 1) 0 0 (zero_mem _)
      (zero_mem _)
    simpa using h

end DerivedGeometry

namespace ComplementaryLemmas.Shifted

variable {k : Type u} [CommRing k] (m : ℤ) {R S T : {A : CommDGAlgCat.{u} k // IsSemifree A}}
  {p q r : ℕ} {n n' n'' : SimplexCategoryᵒᵖ}

/-- The tuple `(R[m], …, R[m])` of `p` free modules on one generator of degree `m`. -/
abbrev tuple (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) (p : ℕ) : SemifreeTuple k :=
  ⟨R, FinPtd.of p, fun _ => SemifreeModule.free R.1.obj fun _ : PUnit.{u + 1} => m⟩

/-- The generator at a position of a level. -/
def gen (R : {A : CommDGAlgCat.{u} k // IsSemifree A}) (p : ℕ) (n : SimplexCategoryᵒᵖ)
    (a : Fin p) : (((tuple m R p).level n).obj a).Homog :=
  ((tuple m R p).levelModule n a).gen PUnit.unit

/-- The differentials of the levels vanish on the generators. -/
theorem differential_levelModule (a : Fin p) (i : PUnit.{u + 1}) :
    ((tuple m R p).levelModule n a).differential i = 0 :=
  Finsupp.mapRange_zero (hf := map_zero ((constIncl R.1).app n).hom.toAlgHom)

/-- The generators are cycles. -/
theorem d_gen (a : Fin p) : (((tuple m R p).level n).obj a).d (gen m R p n a).val = 0 :=
  (SemifreeModule.d_gen ((tuple m R p).levelModule n a) PUnit.unit).trans
    (differential_levelModule m a _)

variable (σ : (tensorForms R.1).obj n ⟶ (tensorForms S.1).obj n')
  (γ : FinPtd.of.{u} p ⟶ FinPtd.of q)

/-- A multilinear map that keeps the generator at a position with one input, and vanishes
otherwise, exists. -/
theorem exists_map (j : Fin q) :
    ∃ g : MultilinearMap σ.hom (fun a => (((tuple m R p).level n).obj a)) (fibre γ j)
        (((tuple m S q).level n').obj j),
      ∀ i : Gens ((tuple m R p).levelModule n) (fibre γ j),
        g.toFun (genTuple i) = if (fibre γ j).card = 1 then (gen m S q n' j).val else 0 :=
  exists_multilinearMap_single (M := (tuple m R p).levelModule n) σ.hom (fibre γ j)
    (fun _ _ => rfl) (fun a i => differential_levelModule m a i) (gen m S q n' j).mem (d_gen m j)

/-- The map that keeps the generators at the positions with one input and is zero at the others. -/
def levelHom : (tuple m R p).level n ⟶ (tuple m S q).level n' where
  algHom := σ
  indexHom := γ
  maps j := Classical.choose (exists_map m σ γ j)

/-- The value on the generators. -/
theorem toFun_levelHom (j : Fin q) (i : Gens ((tuple m R p).levelModule n) (fibre γ j)) :
    ((levelHom m σ γ).maps j).toFun (genTuple i) =
      if (fibre γ j).card = 1 then (gen m S q n' j).val else 0 :=
  Classical.choose_spec (exists_map m σ γ j) i

/-- A map with these values on the generators is this map. -/
theorem eq_levelHom {F : (tuple m R p).level n ⟶ (tuple m S q).level n'} (hA : F.algHom = σ)
    (hI : F.indexHom = γ)
    (h : ∀ (j : Fin q) (i : Gens ((tuple m R p).levelModule n) (fibre F.indexHom j)),
      (F.maps j).toFun (genTuple i) =
        if (fibre F.indexHom j).card = 1 then (gen m S q n' j).val else 0) :
    F = levelHom m σ γ := by
  refine SemifreeTuple.hom_ext_gen (tuple m R p) hA hI fun j i => (h j i).trans ?_
  subst hI
  exact (toFun_levelHom m σ _ j i).symm

/-- The map along identities is the identity. -/
theorem levelHom_id : levelHom m (𝟙 ((tensorForms R.1).obj n)) (𝟙 (FinPtd.of.{u} p)) =
    𝟙 ((tuple m R p).level n) := by
  refine (eq_levelHom m (F := 𝟙 ((tuple m R p).level n)) _ _ rfl rfl fun j i => ?_).symm
  have hj := ModuleTuple.fibre_id (n := FinPtd.of.{u} p) j
  refine Eq.trans ?_ (if_pos (congrArg Finset.card hj)).symm
  exact congrArg DGModule.Homog.val (genTuple_of_mem i (mem_fibre.2 rfl))

/-- The inputs of a composite, over one position. -/
theorem card_fibre_comp (δ : FinPtd.of.{u} q ⟶ FinPtd.of r) (l : Fin r) :
    (fibre (γ ≫ δ : FinPtd.of.{u} p ⟶ FinPtd.of r) l).card =
      ∑ j ∈ fibre δ l, (fibre γ j).card := by
  simp only [Finset.card_eq_sum_ones]
  exact ((isPreimage_fibre γ δ l).sum fun _ => 1).symm

/-- The maps compose, if every position has an input. -/
theorem levelHom_comp (hγ : ∀ j, (fibre γ j).Nonempty)
    (τ : (tensorForms S.1).obj n' ⟶ (tensorForms T.1).obj n'') (δ : FinPtd.of.{u} q ⟶ FinPtd.of r) :
    levelHom m σ γ ≫ levelHom m τ δ = levelHom m (σ ≫ τ) (γ ≫ δ) := by
  refine eq_levelHom m _ _ rfl rfl fun l i => ?_
  let x := MultilinearMap.values (levelHom m σ γ).maps (genTuple i)
  have hi : ∀ j ∈ fibre δ l, ∀ a ∈ fibre γ j, genTuple i a = gen m R p n a := fun j hj a ha =>
    genTuple_of_mem i ((isPreimage_fibre γ δ l a).2 ⟨j, hj, mem_fibre.1 ha⟩)
  have hx : ∀ j ∈ fibre δ l, (x j).val =
      if (fibre γ j).card = 1 then (gen m S q n' j).val else 0 := fun j hj =>
    (((levelHom m σ γ).maps j).congr' fun a ha => (hi j hj a ha).trans (genTuple_of_mem
      (M := (tuple m R p).levelModule n) (fun _ : fibre γ j => PUnit.unit) ha).symm).trans
        (toFun_levelHom m σ γ j fun _ => PUnit.unit)
  change ((crossing _ _ _).negOnePow : ℤ) • ((levelHom m τ δ).maps l).toFun x =
    if (fibre (γ ≫ δ : FinPtd.of.{u} p ⟶ FinPtd.of r) l).card = 1 then _ else 0
  by_cases h : ∀ j ∈ fibre δ l, (fibre γ j).card = 1
  · have hc : (fibre (γ ≫ δ : FinPtd.of.{u} p ⟶ FinPtd.of r) l).card = (fibre δ l).card := by
      rw [card_fibre_comp, Finset.sum_congr rfl h, Finset.card_eq_sum_ones]
    have hg : ((levelHom m τ δ).maps l).toFun x =
        if (fibre δ l).card = 1 then (gen m T r n'' l).val else 0 := by
      refine (((levelHom m τ δ).maps l).congr' fun j hj => ?_).trans
        (toFun_levelHom m τ δ l fun _ => PUnit.unit)
      refine Eq.trans ?_ (genTuple_of_mem (M := (tuple m S q).levelModule n')
        (fun _ : fibre δ l => PUnit.unit) hj).symm
      refine DGModule.Homog.ext ?_ ((hx j hj).trans (if_pos (h j hj)))
      refine (Finset.sum_congr rfl fun a ha =>
        congrArg DGModule.Homog.degree (hi j hj a ha)).trans ?_
      refine (Finset.sum_const m).trans ?_
      rw [h j hj, one_smul]
      rfl
    rw [hg, hc]
    split_ifs with h'
    · rw [crossing_eq_zero, Int.negOnePow_zero, Units.val_one, one_smul]
      intro a ha b hb hab
      exact hab.1.ne (Finset.card_le_one.1 (hc.trans h').le a ha b hb)
    · exact smul_zero _
  · push Not at h
    obtain ⟨j, hj, h⟩ := h
    rw [((levelHom m τ δ).maps l).toFun_eq_zero hj _ ((hx j hj).trans (if_neg h)), smul_zero,
      if_neg]
    rw [card_fibre_comp]
    have h₁ := Finset.single_le_sum (f := fun j => (fibre γ j).card) (fun _ _ => Nat.zero_le _) hj
    have h₂ := (hγ j).card_pos
    omega

/-- Restrictions along maps of simplices keep the generators. -/
theorem levelMap_eq_levelHom (f : n ⟶ n') :
    (tuple m R p).levelMap f = levelHom m ((tensorForms R.1).map f) (𝟙 _) := by
  refine eq_levelHom m _ _ rfl rfl fun j i => ?_
  have hj := ModuleTuple.fibre_id (n := FinPtd.of.{u} p) j
  refine Eq.trans ?_ (if_pos (congrArg Finset.card hj)).symm
  change (tuple m R p).restrict f j (genTuple i j).val = _
  rw [genTuple_of_mem i (mem_fibre.2 rfl)]
  refine (Finsupp.mapRange_single (hf := map_zero ((tensorForms R.1).map f).hom.toAlgHom)).trans ?_
  exact congrArg (Finsupp.single PUnit.unit) (map_one ((tensorForms R.1).map f).hom.toAlgHom)

end ComplementaryLemmas.Shifted
