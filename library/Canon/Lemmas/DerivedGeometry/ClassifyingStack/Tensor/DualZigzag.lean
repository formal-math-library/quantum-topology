import Canon.InfinityCat.Dualisable
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Tensor.OperatorCategory

/-!
# Triangle identities of complexes of comodules

In the category of operators of complexes of comodules a triangle identity can be checked on
values.  Let the coevaluation be `∑ s_i (a_i ⊗ b_i)` and let the evaluation of `(b_i, v)` be
`φ_i v` times the unit.  If `∑ s_i φ_i v a_i = v` for every homogeneous `v` then the composite of
the two is the identity.

## Main results

* `DerivedGeometry.ComoduleTuple.isZigzag_of_values`: the criterion.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.Operators DerivedGeometry.Koszul

noncomputable section

namespace DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]

/-- A map with prescribed map of positions lifts it. -/
theorem isHomLift_of_forall {X Y : ComoduleTuple k H} (F : X ⟶ Y)
    (α : (toFinPtd k H).obj X ⟶ (toFinPtd k H).obj Y) (h : ∀ a, F.1.indexHom a = α a) :
    (toFinPtd k H).IsHomLift α F :=
  (show (toFinPtd k H).map F = α from funext h) ▸ IsHomLift.map (toFinPtd k H) F

/-- A projection after a map into a tuple has the values of that component. -/
theorem comp_projHom_toFun {n : ℕ} {M : Fin n → ComoduleComplex k H} {b : ComoduleTuple k H}
    (h : b ⟶ tup M) (i : Fin n) (j : Fin 1) (x : ∀ a, (b.obj a).toDGModule.Homog) :
    ((h ≫ projHom M i).1.maps j).toFun x = (h.1.maps i).toFun x := by
  refine (comp_toFun h (projHom M i) j (fun a ha c hc hac => ?_) x).trans rfl
  obtain ⟨-, l, l', hl, hl', hlt⟩ := hac
  have key : ∀ a, a ∈ fibre (h.1.indexHom ≫ FinPtd.rho.{u} n i : b.index ⟶ FinPtd.of 1) j →
      h.1.indexHom a = some i := fun a ha => by
    have ha' : (h.1.indexHom a).bind (FinPtd.rho.{u} n i) = some j := mem_fibre.1 ha
    obtain ⟨e, he, he'⟩ := Option.bind_eq_some_iff.1 ha'
    by_cases hei : e = i
    · rw [he, hei]
    · simp [FinPtd.rho, hei] at he'
  obtain rfl := Option.some_injective _ (hl.symm.trans (key a ha))
  obtain rfl := Option.some_injective _ (hl'.symm.trans (key c hc))
  exact lt_irrefl _ hlt

variable (A B : ComoduleComplex k H)

/-- The tuple without members. -/
abbrev emptyTup : ComoduleTuple k H :=
  tup (fun a : Fin 0 => a.elim0)

/-- A pair of complexes. -/
abbrev pairTup : ComoduleTuple k H :=
  tup ![A, B]

/-- The projections of a pair to its members. -/
def pairProjs : ∀ i : Fin 2, pairTup A B ⟶ ![single A, single B] i :=
  Fin.cons (projHom ![A, B] 0) (Fin.cons (projHom ![A, B] 1) finZeroElim)

theorem isOperatorTuple_pairProjs : IsOperatorTuple (toFinPtd k H) (pairProjs A B) := by
  intro i
  fin_cases i
  · exact isStronglyCocartesian_projHom ![A, B] 0
  · exact isStronglyCocartesian_projHom ![A, B] 1

/-- The tuple of homogeneous elements of a pair. -/
def pairElems (x : A.toDGModule.Homog) (y : B.toDGModule.Homog) :
    ∀ a, ((pairTup A B).obj a).toDGModule.Homog :=
  Fin.cons (α := fun a : Fin 2 => (![A, B] a).toDGModule.Homog) x
    (Fin.cons (α := fun a : Fin 1 => (![A, B] a.succ).toDGModule.Homog) y finZeroElim)

/-- The member that was put in. -/
theorem slot_self {p : ℕ} (M : Fin p → ComoduleComplex k H) (x : ∀ a, (M a).toDGModule.Homog)
    (a : Fin p) (z : (M a).toDGModule.Homog) :
    DGModule.slot (M := fun b => (M b).toDGModule) x a z a = z :=
  Function.update_self a z x

/-- A map of positions into the empty set is the only one. -/
theorem hom_eq_of_emptyTup {X : ComoduleTuple k H} (F G : X ⟶ emptyTup) : F = G :=
  hom_ext (funext fun a => by
    rcases h : F.1.indexHom a with _ | j
    · rcases h' : G.1.indexHom a with _ | j
      · rfl
      · exact (show Fin 0 from j).elim0
    · exact (show Fin 0 from j).elim0) fun j => (show Fin 0 from j).elim0

/-- The map to the tuple without members. -/
def toEmptyTup (X : ComoduleTuple k H) : X ⟶ emptyTup :=
  ⟨{ algHom := 𝟙 _
     indexHom := fun _ => none
     maps := fun j => (show Fin 0 from j).elim0 },
    fun j => (show Fin 0 from j).elim0⟩

/-- The map to the tuple without members is universal. -/
theorem isUniversalArrow_toEmptyTup (X : ComoduleTuple k H) :
    IsUniversalArrow (toFinPtd k H) (toEmptyTup X) := by
  obtain ⟨Y, φ, hφ⟩ := exists_isStronglyCocartesian X
    (show (toFinPtd k H).obj X ⟶ FinPtd.of.{u + 1} 0 from fun _ => none)
  have hY' := IsHomLift.codomain_eq (toFinPtd k H)
    (show (toFinPtd k H).obj X ⟶ FinPtd.of.{u + 1} 0 from fun _ => none) φ
  have hY : Y.index.card = 0 := congrArg (fun n : FinPtd.{u + 1} => FinPtd.card n) hY'
  obtain ⟨⟨m⟩, o⟩ := Y
  obtain rfl : m = 0 := hY
  obtain rfl : o = fun a : Fin 0 => a.elim0 := funext fun a => (show Fin 0 from a).elim0
  rw [hom_eq_of_emptyTup (toEmptyTup X) φ]
  exact isUniversalArrow_of_isStronglyCocartesian hφ

variable {A B} {T U : ComoduleComplex k H} {h : emptyTup ⟶ single U}
  {c : pairTup A B ⟶ single T} {η : emptyTup ⟶ single T} {ε : pairTup B A ⟶ single U}

/-- The value of a unit, as a homogeneous element. -/
def unitElem (h : emptyTup ⟶ single U) : U.toDGModule.Homog :=
  ⟨0, (h.1.maps (0 : Fin 1)).toFun fun a => (show Fin 0 from a).elim0, by
    have hm := (h.1.maps (0 : Fin 1)).mem' fun a => (show Fin 0 from a).elim0
    refine (congrArg (fun n => _ ∈ U.toDGModule.deg n) ?_).mp hm
    exact (Finset.sum_congr (show fibre h.1.indexHom (0 : Fin 1) = (∅ : Finset (Fin 0)) from
      Finset.eq_empty_of_forall_notMem fun a => a.elim0) fun _ _ => rfl).trans Finset.sum_empty⟩

/-- **Triangle identities on values.** -/
theorem isZigzag_of_values (hh : (toFinPtd k H).IsStronglyCocartesian (FinPtd.fold 0) h)
    (hc : (toFinPtd k H).IsStronglyCocartesian (FinPtd.fold 2) c)
    (hε : (toFinPtd k H).IsHomLift (FinPtd.fold 2) ε)
    {ι : Type*} [Fintype ι] {d : ι → ℤ} (a : ∀ i, A.deg (d i)) (b : ∀ i, B.deg (-d i))
    (s : ι → k) (φ : ι → A.toComod.carrier → k)
    (hηv : (η.1.maps (0 : Fin 1)).toFun (fun j => (show Fin 0 from j).elim0) =
      ∑ i, s i • (c.1.maps (0 : Fin 1)).toFun
        (pairElems A B ⟨d i, (a i).1, (a i).2⟩ ⟨-d i, (b i).1, (b i).2⟩))
    (hεv : ∀ i (v : A.toDGModule.Homog), (ε.1.maps (0 : Fin 1)).toFun
      (pairElems B A ⟨-d i, (b i).1, (b i).2⟩ v) = φ i v.val • (unitElem h).val)
    (hφ : ∀ i (v : A.toDGModule.Homog), v.degree ≠ d i → φ i v.val = 0)
    (hsum : ∀ v : A.toDGModule.Homog, ∑ i, (s i * φ i v.val) • (a i).1 = v.val) :
    IsZigzag (toFinPtd k H) h (pairProjs A B) (pairProjs B A) c η ε := by
  have hP := isOperatorCategory_toFinPtd k H
  have univ : ∀ {n : ℕ} {M : Fin n → ComoduleComplex k H} {X : ComoduleTuple k H}
      (F : X ⟶ tup M), (∀ i, IsUniversalArrow (toFinPtd k H) (F ≫ projHom M i)) →
      IsUniversalArrow (toFinPtd k H) F := fun F hF =>
    IsOperatorTuple.isUniversalArrow_of_components
      (fun i => isStronglyCocartesian_projHom _ i) hP rfl F hF
  have uproj : ∀ {n : ℕ} (M : Fin n → ComoduleComplex k H) i,
      IsUniversalArrow (toFinPtd k H) (projHom M i) := fun M i =>
    isUniversalArrow_of_isStronglyCocartesian (isStronglyCocartesian_projHom M i)
  have hcI : c.1.indexHom = FinPtd.fold.{u} 2 :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H) (pairTup A B) (single T)
      (FinPtd.fold 2) c hc.toIsHomLift).symm
  have hεI : ε.1.indexHom = FinPtd.fold.{u} 2 :=
    (@IsHomLift.eq_of_isHomLift _ _ _ _ (toFinPtd k H) (pairTup B A) (single U)
      (FinPtd.fold 2) ε hε).symm
  -- the selections of two members of the triple
  obtain ⟨e, ⟨he, hep⟩, -⟩ := existsUnique_comp_projHom (b := tup ![A, B, A]) ![A, B]
    (ofFun ![some (0 : Fin 2), some 1, none])
    (Fin.cons (projHom ![A, B, A] 0) (Fin.cons (projHom ![A, B, A] 1) finZeroElim))
    (by intro i; fin_cases i <;> funext a <;> fin_cases a <;> rfl)
  obtain ⟨e', ⟨he', he'p⟩, -⟩ := existsUnique_comp_projHom (b := tup ![A, B, A]) ![B, A]
    (ofFun ![none, some (0 : Fin 2), some 1])
    (Fin.cons (projHom ![A, B, A] 1) (Fin.cons (projHom ![A, B, A] 2) finZeroElim))
    (by intro i; fin_cases i <;> funext a <;> fin_cases a <;> rfl)
  obtain ⟨l, ⟨hl, hlp⟩, -⟩ := existsUnique_comp_projHom (b := tup ![A, B, A]) ![T, A]
    (ofFun ![some (0 : Fin 2), some 0, some 1])
    (Fin.cons (e ≫ c) (Fin.cons (projHom ![A, B, A] 2) finZeroElim))
    (by
      intro i
      fin_cases i
      · change e.1.indexHom ≫ c.1.indexHom = _
        rw [he, hcI]
        funext a
        fin_cases a <;> rfl
      · funext a
        fin_cases a <;> rfl)
  obtain ⟨rv, ⟨hrv, hrvp⟩, -⟩ := existsUnique_comp_projHom (b := tup ![A, B, A]) ![A, U]
    (ofFun ![some (0 : Fin 2), some 1, some 1])
    (Fin.cons (projHom ![A, B, A] 0) (Fin.cons (e' ≫ ε) finZeroElim))
    (by
      intro i
      fin_cases i
      · funext a
        fin_cases a <;> rfl
      · change e'.1.indexHom ≫ ε.1.indexHom = _
        rw [he', hεI]
        funext a
        fin_cases a <;> rfl)
  obtain ⟨wu, ⟨hwu, hwup⟩, -⟩ := existsUnique_comp_projHom (b := single A) ![A, U]
    (ofFun ![some (0 : Fin 2)])
    (Fin.cons (𝟙 (single A)) (Fin.cons (toEmptyTup (single A) ≫ h) finZeroElim))
    (by intro i; fin_cases i <;> funext a <;> fin_cases a <;> rfl)
  obtain ⟨wc, ⟨hwc, hwcp⟩, -⟩ := existsUnique_comp_projHom (b := single A) ![T, A]
    (ofFun ![some (1 : Fin 2)])
    (Fin.cons (toEmptyTup (single A) ≫ η) (Fin.cons (𝟙 (single A)) finZeroElim))
    (by intro i; fin_cases i <;> funext a <;> fin_cases a <;> rfl)
  -- the unitor and the contraction
  have hwuU : IsUniversalArrow (toFinPtd k H) wu := univ wu fun i => by
    rw [hwup i]
    fin_cases i
    · exact isUniversalArrow_of_isIso (𝟙 (single A))
    · exact (isUniversalArrow_toEmptyTup _).comp (isUniversalArrow_of_isStronglyCocartesian hh)
  have hlU : IsUniversalArrow (toFinPtd k H) l := univ l fun i => by
    rw [hlp i]
    fin_cases i
    · refine IsUniversalArrow.comp (univ e fun i => ?_)
        (isUniversalArrow_of_isStronglyCocartesian hc)
      rw [hep i]
      fin_cases i <;> exact uproj _ _
    · exact uproj _ _
  obtain ⟨r, ⟨hrI, hwr⟩, -⟩ := hwuU (single A) (𝟙 (single A)) (FinPtd.fold 2)
    (funext fun a => by
      change (wu.1.indexHom a).bind _ = some a
      rw [hwu]
      fin_cases a
      rfl)
  obtain ⟨κ, ⟨hκI, hlκ⟩, -⟩ := hlU (single A) (rv ≫ r) (FinPtd.fold 2)
    (funext fun a => by
      change (l.1.indexHom a).bind _ = (rv.1.indexHom a).bind ((toFinPtd k H).map r)
      rw [hl, hrv, hrI]
      fin_cases a <;> rfl)
  have hnc : ∀ {X Y : ComoduleTuple k H} (F : X ⟶ Y),
      (∀ p q, ¬ Crosses F.1.indexHom p q) → ∀ {Z : ComoduleTuple k H} (G : Y ⟶ Z)
        (j : Fin Z.index.card) (x : ∀ p, (X.obj p).toDGModule.Homog),
          ((F ≫ G).1.maps j).toFun x =
            (G.1.maps j).toFun (MultilinearMap.values F.1.maps x) :=
    fun F hF _ G j x => comp_toFun F G j (fun p _ q _ => hF p q) x
  -- the unitor on values
  have hr : ∀ v : A.toDGModule.Homog,
      (r.1.maps (0 : Fin 1)).toFun (pairElems A U v (unitElem h)) = v.val := by
    intro v
    refine Eq.trans ?_ (congrArg (fun F : single A ⟶ single A =>
      (F.1.maps (0 : Fin 1)).toFun fun _ => v) hwr)
    rw [hnc wu (fun p q => crosses_false_of_single _ p q)]
    refine (r.1.maps (0 : Fin 1)).congr' fun p _ => ?_
    refine DGModule.Homog.ext ?_ ?_
    · change _ = ∑ q ∈ fibre wu.1.indexHom p, v.degree
      rw [hwu]
      fin_cases p
      · exact (Finset.sum_singleton (fun _ : Fin 1 => v.degree) 0).symm
      · exact Finset.sum_empty.symm
    · fin_cases p
      · exact (comp_projHom_toFun wu 0 0 _).symm.trans
          (congrArg (fun F : single A ⟶ single A => (F.1.maps (0 : Fin 1)).toFun fun _ => v)
            (hwup 0)) |>.symm
      · refine (((comp_projHom_toFun wu 1 0 fun _ => v).symm.trans
          (congrArg (fun F : single A ⟶ single U => (F.1.maps (0 : Fin 1)).toFun fun _ => v)
            (hwup 1))).trans
              ((hnc _ (fun p q => crosses_false_of_single _ p q) h 0 _).trans ?_)).symm
        exact (h.1.maps (0 : Fin 1)).congr' fun q => (show Fin 0 from q).elim0
  -- the triangle
  have htri : wc ≫ κ = 𝟙 (single A) := by
    refine hom_ext (funext fun p => ?_) fun j x => ?_
    · change (wc.1.indexHom p).bind ((toFinPtd k H).map κ) = some p
      rw [hwc, hκI]
      fin_cases p
      rfl
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    rw [hnc wc fun p q => crosses_false_of_single _ p q]
    let v : A.toDGModule.Homog := x (0 : Fin 1)
    let y₀ := pairElems T A ⟨0, 0, zero_mem _⟩ v
    have hdeg : ∀ i, (c.1.maps (0 : Fin 1)).toFun
        (pairElems A B ⟨d i, (a i).1, (a i).2⟩ ⟨-d i, (b i).1, (b i).2⟩) ∈ T.deg 0 := fun i => by
      have hm := (c.1.maps (0 : Fin 1)).mem'
        (pairElems A B ⟨d i, (a i).1, (a i).2⟩ ⟨-d i, (b i).1, (b i).2⟩)
      refine (congrArg (fun n => _ ∈ T.toDGModule.deg n) ?_).mp hm
      exact ((Finset.sum_congr (show fibre c.1.indexHom (0 : Fin 1) = ({0, 1} : Finset (Fin 2)) by
          rw [hcI]
          exact (show fibre (FinPtd.fold.{u} 2) (0 : Fin 1) = {0, 1} by decide))
            fun _ _ => rfl).trans
        (Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide))).trans (add_neg_cancel (d i))
    have hterm : ∀ i, (κ.1.maps (0 : Fin 1)).toFun (DGModule.slot y₀ (0 : Fin 2)
        ⟨0, s i • (c.1.maps (0 : Fin 1)).toFun
          (pairElems A B ⟨d i, (a i).1, (a i).2⟩ ⟨-d i, (b i).1, (b i).2⟩),
          (T.deg 0).smul_mem _ (hdeg i)⟩) = (s i * φ i v.val) • (a i).1 := by
      intro i
      have hmem : (0 : Fin 2) ∈ fibre κ.1.indexHom (0 : Fin 1) := mem_fibre.2 (by
        rw [show κ.1.indexHom = FinPtd.fold.{u} 2 from hκI]
        rfl)
      refine (map_smul_slot (M := ![T, A]) (κ.1.maps (0 : Fin 1)) hmem y₀ (s i)
        ⟨_, hdeg i⟩).trans ?_
      rw [mul_smul]
      refine congrArg (s i • ·) ?_
      let X : ∀ p, ((tup ![A, B, A]).obj p).toDGModule.Homog :=
        Fin.cons (α := fun p : Fin 3 => (![A, B, A] p).toDGModule.Homog) ⟨d i, (a i).1, (a i).2⟩
          (Fin.cons (α := fun p : Fin 2 => (![A, B, A] p.succ).toDGModule.Homog)
            ⟨-d i, (b i).1, (b i).2⟩ (Fin.cons v finZeroElim))
      have hcrossl : ∀ p q, ¬ Crosses l.1.indexHom p q := hl ▸
        (show ∀ p q : Fin 3, ¬ Crosses (ofFun.{u} ![some (0 : Fin 2), some 0, some 1]) p q by
          decide)
      have hcrossr : ∀ p q, ¬ Crosses rv.1.indexHom p q := hrv ▸
        (show ∀ p q : Fin 3, ¬ Crosses (ofFun.{u} ![some (0 : Fin 2), some 1, some 1]) p q by
          decide)
      have hcrosse : ∀ p q, ¬ Crosses e.1.indexHom p q := he ▸
        (show ∀ p q : Fin 3, ¬ Crosses (ofFun.{u} ![some (0 : Fin 2), some 1, none]) p q by
          decide)
      have hcrosse' : ∀ p q, ¬ Crosses e'.1.indexHom p q := he' ▸
        (show ∀ p q : Fin 3, ¬ Crosses (ofFun.{u} ![none, some (0 : Fin 2), some 1]) p q by
          decide)
      have key := congrArg (fun F : tup ![A, B, A] ⟶ single A =>
        (F.1.maps (0 : Fin 1)).toFun X) hlκ
      rw [hnc l hcrossl, hnc rv hcrossr] at key
      refine Eq.trans (Eq.trans ?_ key) ?_
      · refine (κ.1.maps (0 : Fin 1)).congr' fun p _ => ?_
        refine DGModule.Homog.ext ?_ ?_
        · change _ = ∑ q ∈ fibre l.1.indexHom p, (X q).degree
          rw [hl]
          fin_cases p
          · refine (congrArg DGModule.Homog.degree (Function.update_self (0 : Fin 2) _ y₀)).trans ?_
            exact ((Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 0, some 1])
              (0 : Fin 2) = ({0, 1} : Finset (Fin 3)) by decide) fun _ _ => rfl).trans
                ((Finset.sum_pair (show (0 : Fin 3) ≠ 1 by decide)).trans
                  (add_neg_cancel (d i)))).symm
          · refine (congrArg DGModule.Homog.degree
              (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ y₀)).trans ?_
            exact ((Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 0, some 1])
              (1 : Fin 2) = ({2} : Finset (Fin 3)) by decide) fun _ _ => rfl).trans
                (Finset.sum_singleton (fun q : Fin 3 => (X q).degree) 2)).symm
        · fin_cases p
          · refine Eq.trans (congrArg DGModule.Homog.val (Function.update_self (0 : Fin 2) _ y₀))
              (Eq.symm ((comp_projHom_toFun l 0 0 X).symm.trans
              ((congrArg (fun F : tup ![A, B, A] ⟶ single T => (F.1.maps (0 : Fin 1)).toFun X)
                (hlp 0)).trans ((hnc e hcrosse c 0 X).trans ?_))))
            refine (c.1.maps (0 : Fin 1)).congr' fun q _ => DGModule.Homog.ext ?_ ?_
            · change ∑ q' ∈ fibre e.1.indexHom q, (X q').degree = _
              rw [he]
              fin_cases q
              · exact (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 1, none])
                  (0 : Fin 2) = ({0} : Finset (Fin 3)) by decide) fun _ _ => rfl).trans
                    (Finset.sum_singleton _ _)
              · exact (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 1, none])
                  (1 : Fin 2) = ({1} : Finset (Fin 3)) by decide) fun _ _ => rfl).trans
                    (Finset.sum_singleton _ _)
            · change Fin 2 at q
              match q with
              | 0 =>
                exact (comp_projHom_toFun e 0 0 X).symm.trans
                    (congrArg (fun F : tup ![A, B, A] ⟶ single A =>
                      (F.1.maps (0 : Fin 1)).toFun X) (hep 0))
              | 1 =>
                exact (comp_projHom_toFun e 1 0 X).symm.trans
                    (congrArg (fun F : tup ![A, B, A] ⟶ single B =>
                      (F.1.maps (0 : Fin 1)).toFun X) (hep 1))
          · exact (congrArg DGModule.Homog.val
              (Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide) _ y₀)).trans
              ((comp_projHom_toFun l 1 0 X).symm.trans
              (congrArg (fun F : tup ![A, B, A] ⟶ single A => (F.1.maps (0 : Fin 1)).toFun X)
                (hlp 1))).symm
      · let z : U.toDGModule.Homog := ⟨-d i + v.degree, φ i v.val • (unitElem h).val, by
          by_cases hv : v.degree = d i
          · rw [hv, neg_add_cancel]
            exact (U.deg 0).smul_mem _ (unitElem h).mem
          · rw [hφ i v hv, zero_smul]
            exact zero_mem _⟩
        refine Eq.trans ((r.1.maps (0 : Fin 1)).congr'
          (y := pairElems A U ⟨d i, (a i).1, (a i).2⟩ z) fun p _ => ?_) ?_
        · refine DGModule.Homog.ext ?_ ?_
          · change ∑ q ∈ fibre rv.1.indexHom p, (X q).degree = _
            rw [hrv]
            fin_cases p
            · exact (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 1, some 1])
                (0 : Fin 2) = ({0} : Finset (Fin 3)) by decide) fun _ _ => rfl).trans
                  (Finset.sum_singleton _ _)
            · exact (Finset.sum_congr (show fibre (ofFun.{u} ![some (0 : Fin 2), some 1, some 1])
                (1 : Fin 2) = ({1, 2} : Finset (Fin 3)) by decide) fun _ _ => rfl).trans
                  (Finset.sum_pair (show (1 : Fin 3) ≠ 2 by decide))
          · fin_cases p
            · exact (comp_projHom_toFun rv 0 0 X).symm.trans
                (congrArg (fun F : tup ![A, B, A] ⟶ single A => (F.1.maps (0 : Fin 1)).toFun X)
                  (hrvp 0))
            · refine (comp_projHom_toFun rv 1 0 X).symm.trans
                ((congrArg (fun F : tup ![A, B, A] ⟶ single U => (F.1.maps (0 : Fin 1)).toFun X)
                  (hrvp 1)).trans ((hnc e' hcrosse' ε 0 X).trans ?_))
              refine Eq.trans ((ε.1.maps (0 : Fin 1)).congr' fun q _ => ?_) (hεv i v)
              refine DGModule.Homog.ext ?_ ?_
              · change ∑ q' ∈ fibre e'.1.indexHom q, (X q').degree = _
                rw [he']
                fin_cases q
                · exact (Finset.sum_congr (show fibre (ofFun.{u} ![none, some (0 : Fin 2), some 1])
                    (0 : Fin 2) = ({1} : Finset (Fin 3)) by decide) fun _ _ => rfl).trans
                      (Finset.sum_singleton _ _)
                · exact (Finset.sum_congr (show fibre (ofFun.{u} ![none, some (0 : Fin 2), some 1])
                    (1 : Fin 2) = ({2} : Finset (Fin 3)) by decide) fun _ _ => rfl).trans
                      (Finset.sum_singleton _ _)
              · change Fin 2 at q
                match q with
                | 0 =>
                  exact (comp_projHom_toFun e' 0 0 X).symm.trans
                      (congrArg (fun F : tup ![A, B, A] ⟶ single B =>
                        (F.1.maps (0 : Fin 1)).toFun X) (he'p 0))
                | 1 =>
                  exact (comp_projHom_toFun e' 1 0 X).symm.trans
                      (congrArg (fun F : tup ![A, B, A] ⟶ single A =>
                        (F.1.maps (0 : Fin 1)).toFun X) (he'p 1))
        have hr1 : (1 : Fin 2) ∈ fibre r.1.indexHom (0 : Fin 1) := mem_fibre.2 (by
          rw [show r.1.indexHom = FinPtd.fold.{u} 2 from hrI]
          rfl)
        by_cases hv : v.degree = d i
        · have hz : z = ⟨0, φ i v.val • (unitElem h).val,
              (U.deg 0).smul_mem _ (unitElem h).mem⟩ :=
            DGModule.Homog.ext (by change -d i + v.degree = 0; omega) rfl
          rw [hz]
          refine ((r.1.maps (0 : Fin 1)).congr' fun p _ => ?_).trans
            ((map_smul_slot (M := ![A, U]) (r.1.maps (0 : Fin 1)) hr1
              (pairElems A U ⟨d i, (a i).1, (a i).2⟩ (unitElem h)) (φ i v.val) (n := 0)
              ⟨(unitElem h).val, (unitElem h).mem⟩).trans (congrArg (φ i v.val • ·)
                (((r.1.maps (0 : Fin 1)).congr' fun p _ => ?_).trans
                  (hr ⟨d i, (a i).1, (a i).2⟩))))
          · change Fin 2 at p
            match p with
            | 0 => exact (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _).symm
            | 1 => exact (slot_self ![A, U] _ (1 : Fin 2) _).symm
          · exact congrFun (Function.update_eq_self (1 : Fin 2)
              (pairElems A U ⟨d i, (a i).1, (a i).2⟩ (unitElem h))) p
        · refine Eq.trans ((r.1.maps (0 : Fin 1)).congr' fun p _ => ?_)
            ((map_smul_slot (M := ![A, U]) (r.1.maps (0 : Fin 1)) hr1
              (pairElems A U ⟨d i, (a i).1, (a i).2⟩ (unitElem h)) (0 : k) (n := z.degree)
              ⟨0, zero_mem _⟩).trans (by rw [zero_smul, hφ i v hv, zero_smul]))
          change Fin 2 at p
          match p with
          | 0 => exact (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) _ _).symm
          | 1 =>
            refine Eq.trans (b := (⟨z.degree, ((0 : k) • (⟨0, zero_mem _⟩ : U.deg z.degree)).1,
              ((0 : k) • (⟨0, zero_mem _⟩ : U.deg z.degree)).2⟩ : U.toDGModule.Homog)) ?_
              (slot_self ![A, U] _ (1 : Fin 2) _).symm
            exact DGModule.Homog.ext rfl (by
              change φ i v.val • (unitElem h).val = (0 : k) • (0 : U.toComod.carrier)
              rw [hφ i v hv, zero_smul, zero_smul])
    refine Eq.trans ?_ (hsum v)
    rw [← Finset.sum_congr rfl fun i _ => hterm i]
    refine Eq.trans ?_ ((κ.1.maps (0 : Fin 1)).map_sum (mem_fibre.2 (by
      rw [show κ.1.indexHom = FinPtd.fold.{u} 2 from hκI]
      rfl)) y₀ Finset.univ _ fun i => (T.deg 0).smul_mem _ (hdeg i))
    refine (κ.1.maps (0 : Fin 1)).congr' fun p _ => DGModule.Homog.ext ?_ ?_
    · change ∑ q ∈ fibre wc.1.indexHom p, (x q).degree = _
      rw [hwc]
      fin_cases p
      · exact Finset.sum_empty
      · exact (Finset.sum_singleton (fun q : Fin 1 => (x q).degree) 0)
    · fin_cases p
      · refine (comp_projHom_toFun wc 0 0 x).symm.trans ((congrArg
          (fun F : single A ⟶ single T => (F.1.maps (0 : Fin 1)).toFun x) (hwcp 0)).trans
            ((hnc (toEmptyTup (single A)) (fun p q => crosses_false_of_single _ p q) η 0 x).trans
              ((((η.1.maps (0 : Fin 1)).congr' fun q => (show Fin 0 from q).elim0).trans hηv).trans
                (congrArg DGModule.Homog.val (slot_self ![T, A] y₀ (0 : Fin 2) ⟨0,
                  ∑ i, s i • (c.1.maps (0 : Fin 1)).toFun
                    (pairElems A B ⟨d i, (a i).1, (a i).2⟩ ⟨-d i, (b i).1, (b i).2⟩),
                  sum_mem fun i _ => (T.deg 0).smul_mem _ (hdeg i)⟩)).symm)))
      · exact (comp_projHom_toFun wc 1 0 x).symm.trans (congrArg
          (fun F : single A ⟶ single A => (F.1.maps (0 : Fin 1)).toFun x) (hwcp 1))
  refine ⟨tup ![A, B, A], tup ![T, A], tup ![A, U],
    Fin.cons (projHom ![A, B, A] 0) (Fin.cons (projHom ![A, B, A] 1)
      (Fin.cons (projHom ![A, B, A] 2) finZeroElim)),
    pairProjs T A, pairProjs A U, e, e', l, rv, toEmptyTup (single A), wu, wc, r, κ,
    ⟨fun i => ?_, isOperatorTuple_pairProjs T A, isOperatorTuple_pairProjs A U⟩,
    ⟨isHomLift_of_forall e _ fun p => congrFun he p, hep 0, hep 1⟩,
    ⟨isHomLift_of_forall e' _ fun p => congrFun he' p, he'p 0, he'p 1⟩,
    ⟨isHomLift_of_forall l _ fun p => congrFun hl p, hlp 0, hlp 1⟩,
    ⟨isHomLift_of_forall rv _ fun p => congrFun hrv p, hrvp 0, hrvp 1⟩,
    isHomLift_of_forall _ _ fun p => rfl,
    ⟨isHomLift_of_forall wu _ fun p => congrFun hwu p, hwup 0, hwup 1⟩,
    ⟨isHomLift_of_forall wc _ fun p => congrFun hwc p, hwcp 0, hwcp 1⟩,
    ⟨isHomLift_of_forall r _ fun p => congrFun hrI p, hwr⟩,
    ⟨isHomLift_of_forall κ _ fun p => congrFun hκI p, hlκ, htri⟩⟩
  fin_cases i <;> exact isStronglyCocartesian_projHom _ _

end DerivedGeometry.ComoduleTuple
