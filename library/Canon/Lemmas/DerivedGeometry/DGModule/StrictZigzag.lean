import Canon.Lemmas.DerivedGeometry.DGModule.StrictPairs
import Canon.Lemmas.DerivedGeometry.VectRigid.StrictOperators

/-!
# The triangle identity of two semifree modules on the same generators

Let the generators of `N` correspond to those of `M`, with a coevaluation that is a weighted sum
of the pairs of corresponding generators and an evaluation that is the weighted pairing.  If the
weights multiply to one, the triangle identity holds in the homotopy category of modules.

## Main results

* `DerivedGeometry.isZigzag_strict`: the triangle identity.
-/

universe u

open CategoryTheory InfinityCat DerivedGeometry.Koszul SSet

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The projections of a pair in the homotopy category. -/
noncomputable def pairProjection (M N : SemifreeModule R.1.obj) : ∀ i : Fin 2,
    (strictToHomotopy R).obj (pairTuple M N) ⟶
      ![(strictToHomotopy R).obj (oneOperators R M),
        (strictToHomotopy R).obj (oneOperators R N)] i :=
  fun i => match i with
    | 0 => (strictToHomotopy R).map (tupleProjection (pairTuple M N) (0 : Fin 2))
    | 1 => (strictToHomotopy R).map (tupleProjection (pairTuple M N) (1 : Fin 2))

/-- An equation of strict maps holds in the homotopy category. -/
theorem strictToHomotopy_map_eq {X Y Z : SemifreeOperators R.1} {F : X ⟶ Y} {G : Y ⟶ Z}
    {H : X ⟶ Z} (h : F ≫ G = H) :
    (strictToHomotopy R).map F ≫ (strictToHomotopy R).map G = (strictToHomotopy R).map H :=
  ((strictToHomotopy R).map_comp F G).symm.trans (congrArg _ h)

/-- The projection of a tuple is a universal arrow over `ρ^i`. -/
theorem isStronglyCocartesian_tupleProjection [Algebra ℚ k]
    (h : IsSymmetricMonoidal (modProj (algebraVertex R))) {n : ℕ}
    (X : Fin n → SemifreeModule R.1.obj) (i : Fin n) :
    (homotopyIndex (modProj (algebraVertex R))).IsStronglyCocartesian (FinPtd.rho.{u + 1} n i)
      ((strictToHomotopy R).map (tupleProjection ⟨FinPtd.of n, X⟩ i)) := by
  obtain ⟨b, hb⟩ := exists_tupleProjection_gensEquiv ⟨FinPtd.of n, X⟩ i
  exact isStronglyCocartesian_strictToHomotopy R h _ b hb rfl rfl HEq.rfl

variable {M N : SemifreeModule R.1.obj} [Fintype M.basis] [DecidableEq M.basis]
  (φ : M.basis ≃ N.basis) (hφ : ∀ i, N.degree (φ i) = -M.degree i) (a b : M.basis → ℤ)
  (η : emptyOperators R ⟶ oneOperators R (pairTensor M N))
  (ε : pairTuple N M ⟶ oneOperators R (SemifreeModule.unit R.1.obj))

/-- The map from the triple to the pair of the first member and the unit. -/
noncomputable def rightEvalHom (hεI : ε.1.indexHom = FinPtd.fold.{u} 2) :
    tripleTuple M N ⟶ pairTuple M (SemifreeModule.unit R.1.obj) :=
  tupleHom (ofFun.{u} ![some (0 : Fin 2), some 1, some 1])
    (Fin.cases (tupleProjection (tripleTuple M N) (0 : Fin 3))
      (Fin.cases (lastTwoHom M N ≫ ε) fun c => c.elim0))
    (Fin.cases (by funext x; fin_cases x <;> rfl)
      (Fin.cases (by
        change _ ≫ ε.1.indexHom = _
        rw [hεI]
        funext x
        fin_cases x <;> rfl) fun c => c.elim0))

/-- The coevaluation next to a member. -/
noncomputable def withCoevHom (hηI : η.1.indexHom = FinPtd.fold.{u} 0) :
    oneOperators R M ⟶ pairTuple (pairTensor M N) M :=
  tupleHom (ofFun.{u} ![some (1 : Fin 2)])
    (Fin.cases (toEmptyHom M ≫ η) (Fin.cases (𝟙 _) fun c => c.elim0))
    (Fin.cases (by
        change _ ≫ η.1.indexHom = _
        rw [hηI]
        funext x
        fin_cases x
        rfl)
      (Fin.cases (by funext x; fin_cases x; rfl) fun c => c.elim0))

omit [Fintype M.basis] in
include hφ in
/-- Evaluating after reassociating gives the contraction on generators. -/
theorem contraction_apply (hεI : ε.1.indexHom = FinPtd.fold.{u} 2)
    (hε : ∀ i m, (ε.1.maps (0 : Fin 1)).toFun (genTuple (pairGens N M (φ i) m Finset.univ)) =
      if i = m then b i • ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val else 0)
    {r : pairTuple M (SemifreeModule.unit R.1.obj) ⟶ oneOperators R M}
    (hrI : r.1.indexHom = FinPtd.fold.{u} 2)
    (hrv : ∀ (x : ∀ c, (((pairTuple M (SemifreeModule.unit R.1.obj)).obj c).toDGModule).Homog) i,
      x 0 = M.gen i → x 1 = (SemifreeModule.unit R.1.obj).gen PUnit.unit →
        (r.1.maps (0 : Fin 1)).toFun x = (M.gen i).val)
    {K : pairTuple (pairTensor M N) M ⟶ oneOperators R M}
    (hK : leftAssocHom M N ≫ K = rightEvalHom ε hεI ≫ r) (i l m : M.basis) :
    (K.1.maps (0 : Fin 1)).toFun (genTuple (M := (pairTuple (pairTensor M N) M).obj)
        (pairGens _ _ (pairGens M N i (φ l) Finset.univ) m Finset.univ)) =
      if l = m then b l • (M.gen i).val else 0 := by
  let A := leftAssocHom M N
  let B := rightEvalHom ε hεI
  let U := SemifreeModule.unit R.1.obj
  let e₀ := (U.gen PUnit.unit).val
  let z := genTuple (M := (tripleTuple M N).obj) (tripleGens M N i (φ l) m Finset.univ)
  have z0 : z 0 = M.gen i := genTuple_of_mem _ (Finset.mem_univ _)
  have z1 : z 1 = N.gen (φ l) := genTuple_of_mem _ (Finset.mem_univ _)
  have z2 : z 2 = M.gen m := genTuple_of_mem _ (Finset.mem_univ _)
  have hT := genTuple_pairGens (pairTensor M N) M (pairGens M N i (φ l) Finset.univ) m
    (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
  refine Eq.trans ?_ ((congrArg (fun F : tripleTuple M N ⟶ oneOperators R M =>
    (F.1.maps (0 : Fin 1)).toFun z) hK).trans ?_)
  · refine (comp_maps_eq_of_not_crosses A K (0 : Fin 1) (show ∀ x y : Fin 3,
      ¬ Crosses (ofFun.{u} ![some (0 : Fin 2), some 0, some 1]) x y by decide) z _
      fun (q : Fin 2) _ => ?_).symm
    match q with
    | 0 =>
      refine ⟨(leftAssocHom_zero M N i (φ l) z z0 z1).trans
        (congrArg DGModule.Homog.val hT.1.symm), ?_⟩
      refine (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 0, some 1])
        (0 : Fin 2) = {(0 : Fin 3), 1} by decide) fun _ _ => rfl).trans
          ((Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)).trans ?_)
      refine ((congrArg₂ (· + ·) (congrArg DGModule.Homog.degree z0)
        (congrArg DGModule.Homog.degree z1)).trans ?_).trans
          (congrArg DGModule.Homog.degree hT.1.symm)
      exact ((Fin.sum_univ_two fun c : Fin 2 => ((pairTuple M N).obj c).degree
        (pairGens M N i (φ l) Finset.univ ⟨c, Finset.mem_univ _⟩)).symm.trans
          (Finset.sum_coe_sort (Finset.univ : Finset (Fin 2)) _).symm :)
    | 1 =>
      refine ⟨(leftAssocHom_one M N z).trans (congrArg DGModule.Homog.val (z2.trans hT.2.symm)),
        ?_⟩
      refine (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 0, some 1])
        (1 : Fin 2) = {(2 : Fin 3)} by decide) fun _ _ => rfl).trans
          ((Finset.sum_singleton _ _).trans ?_)
      exact congrArg DGModule.Homog.degree (z2.trans hT.2.symm)
  · -- the evaluation next to the first member, then the unitor
    let y₀ := genTuple (M := (pairTuple M U).obj) (pairGens M U i PUnit.unit Finset.univ)
    have hy₀ := genTuple_pairGens M U i PUnit.unit (Finset.mem_univ (0 : Fin 2))
      (Finset.mem_univ (1 : Fin 2))
    let v : ℤ := if l = m then b l else 0
    have hvmem : v • e₀ ∈ U.toDGModule.deg (N.degree (φ l) + M.degree m) := by
      by_cases hlm : l = m
      · rw [← hlm, hφ, neg_add_cancel]
        exact zsmul_mem (U.gen PUnit.unit).mem _
      · rw [show v = 0 from if_neg hlm, zero_smul]
        exact zero_mem _
    let y := DGModule.slot y₀ (1 : Fin 2) ⟨N.degree (φ l) + M.degree m, v • e₀, hvmem⟩
    have hy0 : y 0 = M.gen i :=
      (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ y₀).trans hy₀.1
    have hy1 : y 1 = ⟨N.degree (φ l) + M.degree m, v • e₀, hvmem⟩ := Function.update_self _ _ y₀
    refine (comp_maps_eq_of_not_crosses B r (0 : Fin 1) (show ∀ x y : Fin 3,
      ¬ Crosses (ofFun.{u} ![some (0 : Fin 2), some 1, some 1]) x y by decide) z y
      fun (q : Fin 2) _ => ?_).trans ?_
    · match q with
      | 0 =>
        refine ⟨(tupleHom_maps (X := tripleTuple M N) (Y := pairTuple M U) _ _ _ (0 : Fin 2)
          z).trans (congrArg DGModule.Homog.val (z0.trans hy0.symm)), ?_⟩
        refine (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 1, some 1])
          (0 : Fin 2) = {(0 : Fin 3)} by decide) fun _ _ => rfl).trans
            ((Finset.sum_singleton _ _).trans ?_)
        exact congrArg DGModule.Homog.degree (z0.trans hy0.symm)
      | 1 =>
        have hw := genTuple_pairGens N M (φ l) m (Finset.mem_univ (0 : Fin 2))
          (Finset.mem_univ (1 : Fin 2))
        refine ⟨(tupleHom_maps (X := tripleTuple M N) (Y := pairTuple M U) _ _ _ (1 : Fin 2)
          z).trans ?_, ?_⟩
        · refine (comp_maps_eq_of_not_crosses (lastTwoHom M N) ε (0 : Fin 1)
            (show ∀ x y : Fin 3, ¬ Crosses (ofFun.{u} ![none, some (0 : Fin 2), some 1]) x y by
              decide) z _ fun (p : Fin 2) _ => ?_).trans
            (((hε l m).trans ?_).trans (congrArg DGModule.Homog.val hy1).symm)
          · match p with
            | 0 =>
              refine ⟨(tupleHom_maps (X := tripleTuple M N) (Y := pairTuple N M) _ _ _
                (0 : Fin 2) z).trans (congrArg DGModule.Homog.val (z1.trans hw.1.symm)), ?_⟩
              refine (Finset.sum_congr (show fibre (ofFun.{u} ![none, some (0 : Fin 2), some 1])
                (0 : Fin 2) = {(1 : Fin 3)} by decide) fun _ _ => rfl).trans
                  ((Finset.sum_singleton _ _).trans ?_)
              exact congrArg DGModule.Homog.degree (z1.trans hw.1.symm)
            | 1 =>
              refine ⟨(tupleHom_maps (X := tripleTuple M N) (Y := pairTuple N M) _ _ _
                (1 : Fin 2) z).trans (congrArg DGModule.Homog.val (z2.trans hw.2.symm)), ?_⟩
              refine (Finset.sum_congr (show fibre (ofFun.{u} ![none, some (0 : Fin 2), some 1])
                (1 : Fin 2) = {(2 : Fin 3)} by decide) fun _ _ => rfl).trans
                  ((Finset.sum_singleton _ _).trans ?_)
              exact congrArg DGModule.Homog.degree (z2.trans hw.2.symm)
          · simp only [v]
            split
            · rfl
            · exact (zero_smul ℤ e₀).symm
        · refine (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 1, some 1])
            (1 : Fin 2) = {(1 : Fin 3), 2} by decide) fun _ _ => rfl).trans
              ((Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide)).trans ?_)
          exact (congrArg₂ (· + ·) (congrArg DGModule.Homog.degree z1)
            (congrArg DGModule.Homog.degree z2)).trans (congrArg DGModule.Homog.degree hy1).symm
    · have hmem : (1 : Fin 2) ∈ fibre r.1.indexHom (0 : Fin 1) := by
        rw [hrI]
        exact (show (1 : Fin 2) ∈ fibre (FinPtd.fold.{u} 2) (0 : Fin 1) by decide)
      by_cases hlm : l = m
      · rw [if_pos hlm]
        have hv : v = b l := if_pos hlm
        have hdeg : N.degree (φ l) + M.degree m = 0 := by
          rw [← hlm, hφ, neg_add_cancel]
        have hy' : y = DGModule.slot y₀ (1 : Fin 2) ⟨0, b l • e₀,
            zsmul_mem (U.gen PUnit.unit).mem _⟩ :=
          congrArg (DGModule.slot y₀ (1 : Fin 2))
            (DGModule.Homog.ext hdeg (congrArg (· • e₀) hv))
        refine (congrArg _ hy').trans ((MultilinearMap.map_zsmul (r.1.maps (0 : Fin 1)) hmem y₀
          (b l) e₀ (U.gen PUnit.unit).mem).trans ?_)
        refine congrArg (b l • ·) (hrv _ i ?_ (Function.update_self _ _ y₀))
        exact (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ y₀).trans hy₀.1
      · rw [if_neg hlm]
        have hy' : y = DGModule.slot y₀ (1 : Fin 2)
            ⟨N.degree (φ l) + M.degree m, (0 : ℤ) • (0 : U.toDGModule.carrier),
              zsmul_mem (zero_mem _) _⟩ :=
          congrArg (DGModule.slot y₀ (1 : Fin 2)) (DGModule.Homog.ext rfl
            ((congrArg (· • e₀) (if_neg hlm : v = 0)).trans
              ((zero_smul ℤ e₀).trans (zero_smul ℤ (0 : U.toDGModule.carrier)).symm)))
        exact (congrArg _ hy').trans ((MultilinearMap.map_zsmul (r.1.maps (0 : Fin 1)) hmem y₀
          0 (0 : U.toDGModule.carrier) (zero_mem _)).trans (zero_smul _ _))

include hφ in
/-- The coevaluation followed by the contraction is the identity. -/
theorem withCoevHom_comp_eq_id (hab : ∀ i, a i * b i = 1)
    (hηI : η.1.indexHom = FinPtd.fold.{u} 0)
    (hη : ∀ x, (η.1.maps (0 : Fin 1)).toFun x =
      ∑ m, a m • ((pairTensor M N).gen (pairGens M N m (φ m) Finset.univ)).val)
    {K : pairTuple (pairTensor M N) M ⟶ oneOperators R M}
    (hKI : K.1.indexHom = FinPtd.fold.{u} 2)
    (hKv : ∀ i l m, (K.1.maps (0 : Fin 1)).toFun
      (genTuple (M := (pairTuple (pairTensor M N) M).obj)
        (pairGens _ _ (pairGens M N i (φ l) Finset.univ) m Finset.univ)) =
      if l = m then b l • (M.gen i).val else 0) :
    withCoevHom η hηI ≫ K = 𝟙 (oneOperators R M) := by
  let J := withCoevHom η hηI
  refine SemifreeOperators.hom_ext_gen ?_ fun (j : Fin 1) g => ?_
  · change _ ≫ K.1.indexHom = _
    rw [hKI]
    funext x
    fin_cases x
    rfl
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  have hg0 : (0 : Fin 1) ∈ fibre (J ≫ K).1.indexHom (0 : Fin 1) := by
    rw [show (J ≫ K).1.indexHom = _ ≫ K.1.indexHom from rfl, hKI]
    exact (show (0 : Fin 1) ∈ fibre ((ofFun.{u} ![some (1 : Fin 2)] :
      FinPtd.of.{u} 1 ⟶ FinPtd.of 2) ≫ FinPtd.fold.{u} 2) (0 : Fin 1) by decide)
  let m : M.basis := g ⟨0, hg0⟩
  let x := genTuple (M := (oneOperators R M).obj) g
  have hx : x 0 = M.gen m := genTuple_of_mem g hg0
  refine Eq.trans ?_ (congrArg DGModule.Homog.val hx).symm
  let T := pairTensor M N
  let P := (pairTuple T M).obj
  let y₀ := genTuple (M := P) (pairGens T M (pairGens M N m (φ m) Finset.univ) m Finset.univ)
  have hy₀ := genTuple_pairGens T M (pairGens M N m (φ m) Finset.univ) m
    (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
  have hdeg : ∀ i, T.degree (pairGens M N i (φ i) Finset.univ) = 0 := fun i => by
    change ∑ c : ↥(Finset.univ : Finset (Fin 2)), ((pairTuple M N).obj c.1).degree
      (pairGens M N i (φ i) Finset.univ c) = 0
    rw [show (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) =
      {⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩} by decide,
      Finset.sum_pair (by decide)]
    exact (congrArg (M.degree i + ·) (hφ i)).trans (add_neg_cancel _)
  have hmemGen : ∀ i, (T.gen (pairGens M N i (φ i) Finset.univ)).val ∈ T.toDGModule.deg 0 :=
    fun i => hdeg i ▸ (T.gen (pairGens M N i (φ i) Finset.univ)).mem
  have hterm : ∀ i, (K.1.maps (0 : Fin 1)).toFun (DGModule.slot y₀ (0 : Fin 2)
      ⟨0, (T.gen (pairGens M N i (φ i) Finset.univ)).val, hmemGen i⟩) =
      if i = m then b i • (M.gen i).val else 0 := fun i => by
    refine ((K.1.maps (0 : Fin 1)).congr' fun (q : Fin 2) _ => ?_).trans (hKv i i m)
    have hT := genTuple_pairGens T M (pairGens M N i (φ i) Finset.univ) m
      (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
    match q with
    | 0 =>
      refine (Function.update_self (0 : Fin 2) _ y₀).trans ?_
      refine Eq.trans ?_ hT.1.symm
      exact DGModule.Homog.ext (hdeg i).symm rfl
    | 1 =>
      refine ((Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ y₀).trans hy₀.2).trans ?_
      exact hT.2.symm
  have hmem : ∀ i, a i • (T.gen (pairGens M N i (φ i) Finset.univ)).val ∈ T.toDGModule.deg 0 :=
    fun i => zsmul_mem (hmemGen i) _
  let y := DGModule.slot (M := fun q => (P q).toDGModule) y₀ (0 : Fin 2)
    ⟨0, ∑ i, a i • (T.gen (pairGens M N i (φ i) Finset.univ)).val, sum_mem fun i _ => hmem i⟩
  refine (comp_maps_eq_of_not_crosses J K (0 : Fin 1) (show ∀ x y : Fin 1,
    ¬ Crosses (ofFun.{u} ![some (1 : Fin 2)]) x y by decide) x y fun (q : Fin 2) _ => ?_).trans ?_
  · match q with
    | 0 =>
      have hy : y (0 : Fin 2) = _ := Function.update_self (0 : Fin 2) _ y₀
      refine ⟨(tupleHom_maps (X := oneOperators R M) (Y := pairTuple T M) _ _ _ (0 : Fin 2)
        x).trans ?_, (Finset.sum_congr (show fibre (ofFun.{u} ![some (1 : Fin 2)]) (0 : Fin 2) =
          (∅ : Finset (Fin 1)) by decide) fun _ _ => rfl).trans
          (Finset.sum_empty.trans (congrArg DGModule.Homog.degree hy).symm)⟩
      exact ((comp_maps_eq_of_not_crosses (toEmptyHom M) η (0 : Fin 1)
        (fun _ _ hc => by obtain ⟨-, j, -, -, -, -⟩ := hc; exact (show Fin 0 from j).elim0) x
        (fun q => (show Fin 0 from q).elim0) fun q _ => (show Fin 0 from q).elim0).trans
          (hη _)).trans (congrArg DGModule.Homog.val hy).symm
    | 1 =>
      have hy : y (1 : Fin 2) = M.gen m :=
        (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ y₀).trans hy₀.2
      refine ⟨(tupleHom_maps (X := oneOperators R M) (Y := pairTuple T M) _ _ _ (1 : Fin 2)
        x).trans (congrArg DGModule.Homog.val (hx.trans hy.symm)), ?_⟩
      refine (Finset.sum_congr (show fibre (ofFun.{u} ![some (1 : Fin 2)]) (1 : Fin 2) =
        {(0 : Fin 1)} by decide) fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans ?_)
      exact congrArg DGModule.Homog.degree (hx.trans hy.symm)
  · have hmem0 : (0 : Fin 2) ∈ fibre K.1.indexHom (0 : Fin 1) := by
      rw [hKI]
      exact (show (0 : Fin 2) ∈ fibre (FinPtd.fold.{u} 2) (0 : Fin 1) by decide)
    refine ((K.1.maps (0 : Fin 1)).map_sum (a := (0 : Fin 2)) hmem0 y₀ Finset.univ _ hmem).trans
      ((Finset.sum_eq_single m (fun i _ hi => ?_) fun hm => absurd (Finset.mem_univ m) hm).trans ?_)
    · refine (MultilinearMap.map_zsmul _ hmem0 y₀ (a i) _ ?_).trans ?_
      · exact hmemGen i
      · exact (congrArg (a i • ·) ((hterm i).trans (if_neg hi))).trans (zsmul_zero _)
    · refine (MultilinearMap.map_zsmul _ hmem0 y₀ (a m) _ (hmemGen m)).trans ?_
      exact ((congrArg (a m • ·) ((hterm m).trans (if_pos rfl))).trans (smul_smul _ _ _)).trans
        ((congrArg (· • (M.gen m).val) (hab m)).trans (one_smul _ _))

include hφ in
/-- **The triangle identity.** -/
theorem isZigzag_strict [Algebra ℚ k] (h : IsSymmetricMonoidal (modProj (algebraVertex R)))
    (hab : ∀ i, a i * b i = 1) (hηI : η.1.indexHom = FinPtd.fold.{u} 0)
    (hη : ∀ x, (η.1.maps (0 : Fin 1)).toFun x =
      ∑ m, a m • ((pairTensor M N).gen (pairGens M N m (φ m) Finset.univ)).val)
    (hεI : ε.1.indexHom = FinPtd.fold.{u} 2)
    (hε : ∀ i m, (ε.1.maps (0 : Fin 1)).toFun (genTuple (pairGens N M (φ i) m Finset.univ)) =
      if i = m then b i • ((SemifreeModule.unit R.1.obj).gen PUnit.unit).val else 0) :
    IsZigzag (homotopyIndex (modProj (algebraVertex R)))
      ((strictToHomotopy R).map (unitOperator R)) (pairProjection M N) (pairProjection N M)
      ((strictToHomotopy R).map (pairMul M N)) ((strictToHomotopy R).map η)
      ((strictToHomotopy R).map ε) := by
  obtain ⟨r, hrI, hr, hrv⟩ := exists_unitorHom M
  obtain ⟨e, he⟩ := exists_leftAssocHom_gensEquiv M N
  let B := rightEvalHom ε hεI
  let A := leftAssocHom M N
  let J := withCoevHom η hηI
  obtain ⟨K, hKI, hK⟩ := exists_fac_of_gensEquiv A e he (B ≫ r) (FinPtd.fold.{u} 2) (by
    change _ = _ ≫ r.1.indexHom
    rw [hrI]
    funext x
    fin_cases x <;> rfl)
  let U := SemifreeModule.unit R.1.obj
  have hJK : J ≫ K = 𝟙 (oneOperators R M) :=
    withCoevHom_comp_eq_id φ hφ a b η hab hηI hη hKI
      (contraction_apply φ hφ b ε hεI hε hrI hrv hK)
  refine ⟨(strictToHomotopy R).obj (tripleTuple M N),
    (strictToHomotopy R).obj (pairTuple (pairTensor M N) M),
    (strictToHomotopy R).obj (pairTuple M U),
    fun i => match i with
      | 0 => (strictToHomotopy R).map (tupleProjection (tripleTuple M N) (0 : Fin 3))
      | 1 => (strictToHomotopy R).map (tupleProjection (tripleTuple M N) (1 : Fin 3))
      | 2 => (strictToHomotopy R).map (tupleProjection (tripleTuple M N) (2 : Fin 3)),
    pairProjection (pairTensor M N) M, pairProjection M U,
    (strictToHomotopy R).map (firstTwoHom M N), (strictToHomotopy R).map (lastTwoHom M N),
    (strictToHomotopy R).map A, (strictToHomotopy R).map B,
    (strictToHomotopy R).map (toEmptyHom M), (strictToHomotopy R).map (withUnitHom M),
    (strictToHomotopy R).map J, (strictToHomotopy R).map r, (strictToHomotopy R).map K,
    ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · match i with
    | 0 => exact isStronglyCocartesian_tupleProjection h ![M, N, M] 0
    | 1 => exact isStronglyCocartesian_tupleProjection h ![M, N, M] 1
    | 2 => exact isStronglyCocartesian_tupleProjection h ![M, N, M] 2
  · match i with
    | 0 => exact isStronglyCocartesian_tupleProjection h ![pairTensor M N, M] 0
    | 1 => exact isStronglyCocartesian_tupleProjection h ![pairTensor M N, M] 1
  · match i with
    | 0 => exact isStronglyCocartesian_tupleProjection h ![M, U] 0
    | 1 => exact isStronglyCocartesian_tupleProjection h ![M, U] 1
  · exact isHomLift_strictToHomotopy R (firstTwoHom M N) rfl rfl HEq.rfl
  · exact strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple M N) _ _ _ (0 : Fin 2))
  · exact strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple M N) _ _ _ (1 : Fin 2))
  · exact isHomLift_strictToHomotopy R (lastTwoHom M N) rfl rfl HEq.rfl
  · exact strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple N M) _ _ _ (0 : Fin 2))
  · exact strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple N M) _ _ _ (1 : Fin 2))
  · exact isHomLift_strictToHomotopy R A rfl rfl HEq.rfl
  · exact (strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple (pairTensor M N) M) _ _ _ (0 : Fin 2))).trans
        ((strictToHomotopy R).map_comp _ _)
  · exact strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple (pairTensor M N) M) _ _ _ (1 : Fin 2))
  · exact isHomLift_strictToHomotopy R B rfl rfl HEq.rfl
  · exact strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple M U) _ _ _ (0 : Fin 2))
  · exact (strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple M U) _ _ _ (1 : Fin 2))).trans
        ((strictToHomotopy R).map_comp _ _)
  · exact isHomLift_strictToHomotopy R (toEmptyHom M) rfl rfl HEq.rfl
  · exact isHomLift_strictToHomotopy R (withUnitHom M) rfl rfl HEq.rfl
  · exact (strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple M U) _ _ _ (0 : Fin 2))).trans
        ((strictToHomotopy R).map_id _)
  · exact (strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple M U) _ _ _ (1 : Fin 2))).trans
        ((strictToHomotopy R).map_comp _ _)
  · exact isHomLift_strictToHomotopy R J rfl rfl HEq.rfl
  · exact (strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple (pairTensor M N) M) _ _ _ (0 : Fin 2))).trans
        ((strictToHomotopy R).map_comp _ _)
  · exact (strictToHomotopy_map_eq
      (tupleHom_comp_tupleProjection (Y := pairTuple (pairTensor M N) M) _ _ _ (1 : Fin 2))).trans
        ((strictToHomotopy R).map_id _)
  · exact isHomLift_strictToHomotopy R r rfl rfl (heq_of_eq hrI)
  · exact (strictToHomotopy_map_eq hr).trans ((strictToHomotopy R).map_id _)
  · exact isHomLift_strictToHomotopy R K rfl rfl (heq_of_eq hKI)
  · exact (strictToHomotopy_map_eq hK).trans ((strictToHomotopy R).map_comp _ _)
  · exact (strictToHomotopy_map_eq hJK).trans ((strictToHomotopy R).map_id _)

end DerivedGeometry
